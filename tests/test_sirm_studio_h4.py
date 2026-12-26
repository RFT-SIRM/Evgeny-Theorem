# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Evgeny Zaprudnov

from fractions import Fraction
import math

import numpy as np
import pytest

from graph.sg_graph import sg_tree_graph_with_faces
from operators.operators import build_su2_bundle
from reproducibility.sirm_studio_h4 import (
    BLOCK_SIZE,
    ZERO,
    _offsets,
    build_operator,
    build_sg_graph,
    gaussian_from_payload,
    gaussian_payload,
    matrix_block,
    su2_rotation,
)


def z_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def z_mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def matmul(a, b):
    out = [[ZERO for _ in range(len(b[0]))] for _ in range(len(a))]
    for i in range(len(a)):
        for k in range(len(b)):
            for j in range(len(b[0])):
                out[i][j] = z_add(out[i][j], z_mul(a[i][k], b[k][j]))
    return out


def trace(a):
    value = ZERO
    for i in range(len(a)):
        value = z_add(value, a[i][i])
    return value


def block_trace_four(matrix):
    ranges = _offsets(len(matrix))
    blocks = {}
    for i, row_range in enumerate(ranges):
        for j, col_range in enumerate(ranges):
            block = matrix_block(matrix, row_range, col_range)
            if block is not None:
                blocks[(i, j)] = block
    squared = {}
    for i in range(len(ranges)):
        for j in range(len(ranges)):
            partials = [
                matmul(blocks[(i, k)], blocks[(k, j)])
                for k in range(len(ranges))
                if (i, k) in blocks and (k, j) in blocks
            ]
            if partials:
                total = partials[0]
                for part in partials[1:]:
                    total = [
                        [z_add(total[r][c], part[r][c]) for c in range(len(total[0]))]
                        for r in range(len(total))
                    ]
                squared[(i, j)] = total
    result = ZERO
    for i in range(len(ranges)):
        for j in range(i, len(ranges)):
            if (i, j) not in squared or (j, i) not in squared:
                continue
            contribution = trace(matmul(squared[(i, j)], squared[(j, i)]))
            multiplier = 1 if i == j else 2
            result = z_add(result, (multiplier * contribution[0], multiplier * contribution[1]))
    return result


@pytest.mark.parametrize(
    "level,vertices,edges,faces",
    [(1, 6, 9, 3), (2, 15, 27, 9), (3, 42, 81, 27)],
)
def test_graph_reconstruction_matches_repository_counts(level, vertices, edges, faces):
    v, e, f = build_sg_graph(level)
    assert (len(v), len(e), len(f)) == (vertices, edges, faces)


def test_graph_indexing_and_face_order_match_the_repository_builder():
    for level in (1, 2, 3):
        vertices, edges, faces = build_sg_graph(level)
        source_vertices, source_edges, source_faces = sg_tree_graph_with_faces(level)
        assert [(float(x), float(y)) for x, y in vertices] == source_vertices
        assert set(edges) == {tuple(sorted(edge)) for edge in source_edges}
        assert faces == source_faces


def test_exact_rotation_matrices_are_unitary():
    c, s = Fraction(4, 5), Fraction(3, 5)
    rotations = [su2_rotation(axis, c, s) for axis in range(3)]
    for u in rotations:
        for i in range(2):
            for j in range(2):
                value = ZERO
                for k in range(2):
                    conjugate = (u[k][i][0], -u[k][i][1])
                    value = z_add(value, z_mul(conjugate, u[k][j]))
                assert value == ((Fraction(1) if i == j else Fraction(0)), Fraction(0))


def test_operator_is_hermitian_and_control_differs_from_noncommuting():
    c, s = Fraction(4, 5), Fraction(3, 5)
    noncommuting = build_operator(1, False, c, s)
    commuting = build_operator(1, True, c, s)
    assert len(noncommuting) == len(commuting) == 12
    assert noncommuting != commuting
    for operator in (noncommuting, commuting):
        for i in range(12):
            for j in range(12):
                assert operator[i][j] == (operator[j][i][0], -operator[j][i][1])


@pytest.mark.parametrize("level", [1, 2, 3])
@pytest.mark.parametrize("commuting", [False, True])
def test_operator_matches_repository_builder(level, commuting):
    cosine, sine = Fraction(4, 5), Fraction(3, 5)
    theta = 2 * math.atan2(float(sine), float(cosine))
    exact = build_operator(level, commuting, cosine, sine)
    source, _ = build_su2_bundle(level, theta, commuting=commuting)
    exact_float = np.array(
        [[complex(float(real), float(imag)) for real, imag in row] for row in exact],
        dtype=complex,
    )
    assert np.allclose(exact_float, source, rtol=0.0, atol=2e-15)


@pytest.mark.parametrize("level", [1, 2])
def test_exact_direct_trace_defect_matches_h4_formula(level):
    c, s = Fraction(4, 5), Fraction(3, 5)
    noncommuting = build_operator(level, False, c, s)
    commuting = build_operator(level, True, c, s)
    noncommuting_squared = matmul(noncommuting, noncommuting)
    commuting_squared = matmul(commuting, commuting)
    trace_noncommuting = trace(matmul(noncommuting_squared, noncommuting_squared))
    trace_commuting = trace(matmul(commuting_squared, commuting_squared))
    defect = (trace_noncommuting[0] - trace_commuting[0], trace_noncommuting[1] - trace_commuting[1])
    expected = Fraction(-144 * (3 ** (level - 1) + 1), 25)
    assert defect == (expected, Fraction(0))


def test_block_partition_obeys_core_matrix_entry_limit():
    for dimension in (12, 30, 84):
        ranges = _offsets(dimension)
        assert ranges[0][0] == 0 and ranges[-1][1] == dimension
        assert all(end > start for start, end in ranges)
        assert all((end - start) <= BLOCK_SIZE for start, end in ranges)
        assert all((r1 - r0) * (c1 - c0) <= 256 for r0, r1 in ranges for c0, c1 in ranges)


def test_gaussian_payload_round_trip_is_exact():
    value = (Fraction(-7, 12), Fraction(5, 18))
    assert gaussian_from_payload(gaussian_payload(value)) == value


def test_zero_matrix_blocks_are_elided():
    matrix = [[ZERO, ZERO], [ZERO, ZERO]]
    assert matrix_block(matrix, (0, 2), (0, 2)) is None


def test_block_trace_decomposition_matches_full_trace_at_level_two():
    operator = build_operator(2, commuting=False, cosine=Fraction(4, 5), sine=Fraction(3, 5))
    full_squared = matmul(operator, operator)
    full_trace = trace(matmul(full_squared, full_squared))
    assert block_trace_four(operator) == full_trace
