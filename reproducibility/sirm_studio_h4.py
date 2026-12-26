# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Evgeny Zaprudnov

"""Run Evgeny's H4 trace-defect experiment through a local SIRM-Studio instance.

The graph and SU(2) edge blocks are assembled with exact rational Gaussian
entries. Every matrix product, matrix sum, matrix trace, and final scalar
reduction is submitted to SIRM-Studio and executed by the pinned ARITHION
engine through SIRM-Core.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from datetime import UTC, datetime
from fractions import Fraction
from pathlib import Path
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

Rational = Fraction
Gaussian = tuple[Fraction, Fraction]  # (real, imaginary)
Matrix = list[list[Gaussian]]
ZERO: Gaussian = (Fraction(0), Fraction(0))
ONE: Gaussian = (Fraction(1), Fraction(0))
BLOCK_SIZE = 16  # 16 x 16 = 256 scalar entries, the published Core limit.
EXPECTED_ARITHION_VERSION = "0.2.1"


class ExperimentError(RuntimeError):
    """A local service, contract, or exact-result check failed."""


def zadd(left: Gaussian, right: Gaussian) -> Gaussian:
    return left[0] + right[0], left[1] + right[1]


def zneg(value: Gaussian) -> Gaussian:
    return -value[0], -value[1]


def zconj(value: Gaussian) -> Gaussian:
    return value[0], -value[1]


def q_payload(value: Rational) -> dict[str, str]:
    return {"numerator": str(value.numerator), "denominator": str(value.denominator)}


def gaussian_payload(value: Gaussian) -> dict[str, dict[str, str]]:
    return {"real": q_payload(value[0]), "imag": q_payload(value[1])}


def gaussian_from_payload(value: dict[str, Any]) -> Gaussian:
    try:
        real = value["real"]
        imag = value["imag"]
        return (
            Fraction(int(real["numerator"]), int(real["denominator"])),
            Fraction(int(imag["numerator"]), int(imag["denominator"])),
        )
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        raise ExperimentError("Studio returned a malformed Q(i) scalar") from exc


def _offsets(size: int, block_size: int = BLOCK_SIZE) -> list[tuple[int, int]]:
    if size < 1:
        raise ValueError("matrix dimension must be positive")
    return [(start, min(start + block_size, size)) for start in range(0, size, block_size)]


def build_sg_graph(level: int):
    """Reproduce the repository's tree-of-triangles graph with exact coordinates."""
    if level < 1:
        raise ValueError("the theorem is stated for levels m >= 1")

    vertices = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
    ]
    edges = [(0, 1), (1, 2), (0, 2)]
    faces = None
    offsets = [
        (Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2)),
    ]

    for _ in range(level):
        new_vertices: list[tuple[Fraction, Fraction]] = []
        vertex_index: dict[tuple[Fraction, Fraction], int] = {}
        new_edges: set[tuple[int, int]] = set()
        maps: list[dict[int, int]] = []

        for ox, oy in offsets:
            mapping: dict[int, int] = {}
            for index, (x, y) in enumerate(vertices):
                point = (x / 2 + ox, y / 2 + oy)
                if point not in vertex_index:
                    vertex_index[point] = len(new_vertices)
                    new_vertices.append(point)
                mapping[index] = vertex_index[point]
            maps.append(mapping)

        new_faces: list[tuple[int, int, int]] = []
        for mapping in maps:
            for a, b in edges:
                new_edges.add(tuple(sorted((mapping[a], mapping[b]))))
            if faces is None:
                new_faces.append((mapping[0], mapping[1], mapping[2]))
            else:
                for face in faces:
                    new_faces.append(tuple(mapping[v] for v in face))

        vertices = new_vertices
        edges = sorted(new_edges)
        faces = new_faces

    assert faces is not None
    return vertices, edges, faces


def su2_rotation(axis: int, cosine: Rational, sine: Rational) -> Matrix:
    """Exact exp(-i theta sigma_axis / 2) for rational sine and cosine."""
    c, s = cosine, sine
    if axis == 0:  # sigma_x
        return [[(c, 0), (0, -s)], [(0, -s), (c, 0)]]
    if axis == 1:  # sigma_y
        return [[(c, 0), (-s, 0)], [(s, 0), (c, 0)]]
    if axis == 2:  # sigma_z
        return [[(c, -s), ZERO], [ZERO, (c, s)]]
    raise ValueError("SU(2) axis must be 0, 1, or 2")


def build_operator(level: int, commuting: bool, cosine: Rational, sine: Rational) -> Matrix:
    """Build the 2|V| x 2|V| Hermitian SU(2)-bundle Laplacian over Q(i)."""
    vertices, edges, faces = build_sg_graph(level)
    vertex_count = len(vertices)
    dimension = 2 * vertex_count
    degree = [0] * vertex_count
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1

    matrix: Matrix = [[ZERO for _ in range(dimension)] for _ in range(dimension)]
    for vertex, value in enumerate(degree):
        matrix[2 * vertex][2 * vertex] = (Fraction(value), Fraction(0))
        matrix[2 * vertex + 1][2 * vertex + 1] = (Fraction(value), Fraction(0))

    flux_edges: dict[tuple[int, int], Matrix] = {}
    for face_index, (a, b, _c) in enumerate(faces):
        axis = 2 if commuting else face_index % 3
        flux_edges[tuple(sorted((a, b)))] = su2_rotation(axis, cosine, sine)

    for a, b in edges:
        unitary = flux_edges.get(tuple(sorted((a, b))))
        if unitary is None:
            unitary = [[ONE, ZERO], [ZERO, ONE]]
        for row in range(2):
            for column in range(2):
                value = zneg(unitary[row][column])
                matrix[2 * a + row][2 * b + column] = value
                matrix[2 * b + column][2 * a + row] = zneg(zconj(unitary[row][column]))

    return matrix


def matrix_block(matrix: Matrix, row_range: tuple[int, int], col_range: tuple[int, int]) -> Matrix | None:
    r0, r1 = row_range
    c0, c1 = col_range
    block = [row[c0:c1] for row in matrix[r0:r1]]
    if all(value == ZERO for row in block for value in row):
        return None
    return block


def matrix_payload(matrix: Matrix) -> list[list[dict[str, dict[str, str]]]]:
    return [[gaussian_payload(value) for value in row] for row in matrix]


def q_expr(value: Rational) -> dict[str, Any]:
    return {"op": "q", **q_payload(value)}


def gaussian_expr(value: Gaussian) -> dict[str, Any]:
    return {"op": "gq", "real": q_payload(value[0]), "imag": q_payload(value[1])}


def combine_sum(expressions: list[dict[str, Any]]) -> dict[str, Any]:
    if not expressions:
        return gaussian_expr(ZERO)
    current = expressions
    while len(current) > 1:
        next_level = []
        for index in range(0, len(current), 2):
            if index + 1 == len(current):
                next_level.append(current[index])
            else:
                next_level.append({"op": "add", "left": current[index], "right": current[index + 1]})
        current = next_level
    return current[0]


@dataclass
class StudioClient:
    base_url: str
    timeout: float = 60.0
    request_count: int = 0

    def __post_init__(self) -> None:
        parsed = urlsplit(self.base_url)
        if (
            parsed.scheme != "http"
            or parsed.hostname not in {"127.0.0.1", "localhost"}
            or parsed.path not in {"", "/"}
            or parsed.query
            or parsed.fragment
            or parsed.username is not None
            or parsed.password is not None
        ):
            raise ValueError("SIRM-Studio must be reached over a plain loopback HTTP URL")
        self.base_url = self.base_url.rstrip("/")

    def _request(self, path: str, body: dict[str, Any] | None = None) -> dict[str, Any]:
        data = None
        headers = {"Accept": "application/json"}
        method = "GET"
        if body is not None:
            data = json.dumps(body, ensure_ascii=True, allow_nan=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
            headers["Content-Type"] = "application/json"
            method = "POST"
        request = Request(self.base_url + path, data=data, headers=headers, method=method)
        try:
            with urlopen(request, timeout=self.timeout) as response:
                payload = response.read(8 * 1024 * 1024 + 1)
                if len(payload) > 8 * 1024 * 1024:
                    raise ExperimentError("Studio response exceeded 8 MiB")
                value = json.loads(payload.decode("utf-8"))
        except HTTPError as exc:
            detail = exc.read(64 * 1024).decode("utf-8", errors="replace")
            raise ExperimentError(f"Studio returned HTTP {exc.code} for {path}: {detail}") from exc
        except (URLError, TimeoutError, OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ExperimentError(f"Could not complete {method} {path}: {exc}") from exc
        if not isinstance(value, dict):
            raise ExperimentError(f"Studio returned a non-object response for {path}")
        if method == "POST":
            self.request_count += 1
            if value.get("status") != "EXACT_COMPUTATION":
                raise ExperimentError(f"The engine did not return EXACT_COMPUTATION: {value}")
            engine = value.get("engine", {})
            if engine.get("name") != "ARITHION" or engine.get("version") != EXPECTED_ARITHION_VERSION:
                raise ExperimentError(f"Unexpected engine metadata: {engine}")
        return value

    def verify_ready(self) -> dict[str, Any]:
        health = self._request("/api/health")
        if health.get("service") != "SIRM-Studio" or health.get("status") != "READY":
            raise ExperimentError(f"SIRM-Studio is not READY: {health}")
        core = health.get("core", {})
        if core.get("status") != "READY":
            raise ExperimentError(f"SIRM-Core is not READY: {core}")
        arithion = core.get("arithion", {})
        if arithion.get("version") != EXPECTED_ARITHION_VERSION:
            raise ExperimentError(f"Expected ARITHION {EXPECTED_ARITHION_VERSION}: {arithion}")

        document = self._request("/api/capabilities")
        capabilities = {item.get("id") for item in document.get("upstream", {}).get("capabilities", [])}
        required = {"matrix:multiply:Q(i)", "matrix:add:Q(i)", "matrix:trace:Q(i)", "scalar-expression:Q(i)"}
        missing = sorted(required - capabilities)
        if missing:
            raise ExperimentError(f"The running Core does not expose required capabilities: {missing}")
        return health

    def compute_matrix(self, operation: str, left: Matrix, right: Matrix | None = None) -> Matrix | Gaussian:
        task: dict[str, Any] = {
            "kind": "matrix",
            "operation": operation,
            "field": "Q(i)",
            "left": matrix_payload(left),
        }
        if operation in {"add", "multiply"}:
            if right is None:
                raise ValueError(f"operation {operation} requires a right matrix")
            task["right"] = matrix_payload(right)
        response = self._request("/api/compute", task)
        result = response.get("result", {})
        if not isinstance(result, dict) or result.get("field") != "Q(i)":
            raise ExperimentError("Studio returned a malformed Q(i) matrix result")
        value = result.get("value")
        if operation == "trace":
            if not isinstance(value, dict):
                raise ExperimentError("Studio returned a malformed matrix trace")
            return gaussian_from_payload(value)
        if not isinstance(value, dict) or not isinstance(value.get("rows"), list):
            raise ExperimentError("Studio returned a malformed matrix result")
        rows = [
            [gaussian_from_payload(entry) for entry in row]
            for row in value["rows"]
        ]
        expected_rows = len(left)
        expected_columns = len(right[0]) if right is not None else 0
        if len(rows) != expected_rows or any(len(row) != expected_columns for row in rows):
            raise ExperimentError("Studio returned a matrix with an unexpected shape")
        if value.get("shape") != [expected_rows, expected_columns]:
            raise ExperimentError("Studio returned inconsistent matrix shape metadata")
        return rows

    def compute_scalar(self, expression: dict[str, Any]) -> Gaussian:
        response = self._request(
            "/api/compute",
            {"kind": "scalar-expression", "field": "Q(i)", "expression": expression},
        )
        return gaussian_from_payload(response.get("result", {}).get("value", {}))


def trace_four_via_studio(client: StudioClient, operator: Matrix) -> tuple[Gaussian, dict[str, int]]:
    """Compute Tr(H^4) as sum_ab Tr((H^2)_ab (H^2)_ba), through the API."""
    dimension = len(operator)
    ranges = _offsets(dimension)
    block_count = len(ranges)
    first_power: dict[tuple[int, int], Matrix] = {}
    input_blocks: dict[tuple[int, int], Matrix] = {}

    for row_index, row_range in enumerate(ranges):
        for col_index, col_range in enumerate(ranges):
            block = matrix_block(operator, row_range, col_range)
            if block is not None:
                input_blocks[(row_index, col_index)] = block

    multiplication_count = 0
    addition_count = 0
    for row_index in range(block_count):
        for col_index in range(block_count):
            partials: list[Matrix] = []
            for inner_index in range(block_count):
                left = input_blocks.get((row_index, inner_index))
                right = input_blocks.get((inner_index, col_index))
                if left is None or right is None:
                    continue
                product = client.compute_matrix("multiply", left, right)
                assert isinstance(product, list)
                partials.append(product)
                multiplication_count += 1
            if not partials:
                continue
            accumulator = partials[0]
            for partial in partials[1:]:
                summed = client.compute_matrix("add", accumulator, partial)
                assert isinstance(summed, list)
                accumulator = summed
                addition_count += 1
            first_power[(row_index, col_index)] = accumulator

    trace_terms: list[dict[str, Any]] = []
    trace_products = 0
    trace_calls = 0
    for row_index in range(block_count):
        for col_index in range(row_index, block_count):
            left = first_power.get((row_index, col_index))
            right = first_power.get((col_index, row_index))
            if left is None or right is None:
                continue
            product = client.compute_matrix("multiply", left, right)
            assert isinstance(product, list)
            trace_products += 1
            value = client.compute_matrix("trace", product)
            assert isinstance(value, tuple)
            trace_calls += 1
            term = gaussian_expr(value)
            if row_index != col_index:
                term = {"op": "mul", "left": q_expr(Fraction(2)), "right": term}
            trace_terms.append(term)

    total = client.compute_scalar(combine_sum(trace_terms))
    return total, {
        "operator_blocks": len(input_blocks),
        "squared_blocks": len(first_power),
        "block_multiplications_for_H2": multiplication_count,
        "block_additions_for_H2": addition_count,
        "products_for_trace_H4": trace_products,
        "trace_calls": trace_calls,
    }


def run_experiment(base_url: str, levels: list[int], timeout: float) -> dict[str, Any]:
    cosine = Fraction(4, 5)
    sine = Fraction(3, 5)
    client = StudioClient(base_url, timeout)
    health = client.verify_ready()
    rows: list[dict[str, Any]] = []

    for level in levels:
        ordinary = build_operator(level, commuting=False, cosine=cosine, sine=sine)
        control = build_operator(level, commuting=True, cosine=cosine, sine=sine)
        noncommuting_trace, noncommuting_metrics = trace_four_via_studio(client, ordinary)
        commuting_trace, commuting_metrics = trace_four_via_studio(client, control)
        difference = client.compute_scalar(
            {
                "op": "sub",
                "left": gaussian_expr(noncommuting_trace),
                "right": gaussian_expr(commuting_trace),
            }
        )
        expected = Fraction(-144 * (3 ** (level - 1) + 1), 25)
        expected_value = (expected, Fraction(0))
        passed = difference == expected_value
        rows.append(
            {
                "level": level,
                "vertices": len(ordinary) // 2,
                "hilbert_dimension": len(ordinary),
                "angle_parameter": {"cos_theta_over_2": "4/5", "sin_theta_over_2": "3/5"},
                "trace_noncommuting": gaussian_payload(noncommuting_trace),
                "trace_commuting_control": gaussian_payload(commuting_trace),
                "computed_defect": gaussian_payload(difference),
                "closed_form_defect": gaussian_payload(expected_value),
                "exact_match": passed,
                "noncommuting_engine_operations": noncommuting_metrics,
                "commuting_engine_operations": commuting_metrics,
            }
        )
        if not passed:
            raise ExperimentError(f"H4 identity mismatch at level {level}: {rows[-1]}")
        print(f"level {level}: EXACT MATCH; Tr(Hc^4)-Tr(Hc'^4) = {expected}", flush=True)

    return {
        "experiment": "Evgeny-Theorem H4 through SIRM-Studio",
        "created_utc": datetime.now(UTC).isoformat(),
        "studio": {
            "url": base_url,
            "version": health.get("version"),
            "core_status": health.get("core", {}).get("status"),
            "arithion": health.get("core", {}).get("arithion"),
        },
        "arithmetic": "exact Q(i); cos(theta/2)=4/5; sin(theta/2)=3/5",
        "operation_count": client.request_count,
        "evidence_boundary": (
            "Each engine operation is EXACT_COMPUTATION. This experiment checks finite graph instances; "
            "it does not replace the all-level, all-angle Lean theorem or upgrade evidence to KERNEL_CHECKED."
        ),
        "levels": rows,
        "all_levels_passed": all(row["exact_match"] for row in rows),
    }


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--studio-url", default="http://127.0.0.1:8770", help="Local SIRM-Studio URL")
    parser.add_argument("--levels", nargs="+", type=int, default=[1, 2, 3], help="SG refinement levels (default: 1 2 3)")
    parser.add_argument("--timeout", type=float, default=60.0, help="Per-request timeout in seconds")
    parser.add_argument("--output", type=Path, default=Path("sirm-studio-h4-report.json"), help="JSON report path")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.levels or any(level < 1 or level > 3 for level in args.levels):
        print("This first integration run supports levels 1 through 3.", file=sys.stderr)
        return 2
    if args.timeout <= 0:
        print("--timeout must be positive.", file=sys.stderr)
        return 2
    try:
        report = run_experiment(args.studio_url, args.levels, args.timeout)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    except (ExperimentError, ValueError, OSError) as exc:
        print(f"EXPERIMENT FAILED: {exc}", file=sys.stderr)
        return 1
    print(f"Report: {args.output}")
    print(f"Studio compute operations: {report['operation_count']}")
    print("RESULT: ALL REQUESTED LEVELS MATCHED EXACTLY")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
