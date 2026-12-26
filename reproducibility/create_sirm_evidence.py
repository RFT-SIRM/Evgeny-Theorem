#!/usr/bin/env python3
"""Create a commit-bound SIRM evidence record from the H4 Studio report."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
from typing import Any

EXPECTED = {
    1: (6, 12, Fraction(-288, 25)),
    2: (15, 30, Fraction(-576, 25)),
    3: (42, 84, Fraction(-288, 5)),
}
STUDIO_VERSION = "0.1.0"
ARITHION_VERSION = "0.2.1"
ARITHION_COMMIT = "57f6454d4caecd32f795beae703561c881d8bdf8"


def reject(message: str) -> None:
    raise SystemExit(f"SIRM evidence record rejected: {message}")


def rational(value: Any, where: str) -> Fraction:
    if not isinstance(value, dict) or set(value) != {"numerator", "denominator"}:
        reject(f"{where} is not a canonical rational")
    try:
        n_text, d_text = value["numerator"], value["denominator"]
        if not isinstance(n_text, str) or not isinstance(d_text, str):
            reject(f"{where} numerator and denominator must be strings")
        n, d = int(n_text), int(d_text)
        result = Fraction(n, d)
        if d <= 0 or str(result.numerator) != n_text or str(result.denominator) != d_text:
            reject(f"{where} is not a reduced canonical rational")
        return result
    except (ValueError, ZeroDivisionError):
        reject(f"{where} is malformed")


def gaussian(value: Any, where: str) -> tuple[Fraction, Fraction]:
    if not isinstance(value, dict) or set(value) != {"real", "imag"}:
        reject(f"{where} is not a Q(i) scalar")
    return rational(value["real"], f"{where}.real"), rational(value["imag"], f"{where}.imag")


def validate(report: dict[str, Any]) -> list[dict[str, Any]]:
    if report.get("experiment") != "Evgeny-Theorem H4 through SIRM-Studio":
        reject("unexpected experiment identity")
    if report.get("all_levels_passed") is not True:
        reject("not all levels passed")
    if report.get("arithmetic") != "exact Q(i); cos(theta/2)=4/5; sin(theta/2)=3/5":
        reject("unexpected exact arithmetic point")
    if not isinstance(report.get("operation_count"), int) or report["operation_count"] < 1:
        reject("invalid operation count")

    studio = report.get("studio", {})
    engine = studio.get("arithion", {})
    if studio.get("version") != STUDIO_VERSION or studio.get("core_status") != "READY":
        reject("SIRM-Studio or SIRM-Core is not at the required ready state")
    if (
        engine.get("name") != "ARITHION"
        or engine.get("version") != ARITHION_VERSION
        or engine.get("pinned_version") != ARITHION_VERSION
        or engine.get("commit") != ARITHION_COMMIT
    ):
        reject("ARITHION version or pinned commit mismatch")

    levels = report.get("levels")
    if not isinstance(levels, list) or [x.get("level") for x in levels] != [1, 2, 3]:
        reject("expected exactly levels 1, 2, and 3")

    checked = []
    for item in levels:
        level = item["level"]
        vertices, dimension, expected = EXPECTED[level]
        if (item.get("vertices"), item.get("hilbert_dimension")) != (vertices, dimension):
            reject(f"level {level}: graph dimensions do not match")
        if item.get("angle_parameter") != {
            "cos_theta_over_2": "4/5",
            "sin_theta_over_2": "3/5",
        }:
            reject(f"level {level}: exact angle parameter mismatch")
        noncommuting = gaussian(item.get("trace_noncommuting"), f"level {level} noncommuting trace")
        commuting = gaussian(item.get("trace_commuting_control"), f"level {level} commuting trace")
        computed = gaussian(item.get("computed_defect"), f"level {level} computed defect")
        closed = gaussian(item.get("closed_form_defect"), f"level {level} closed form")
        if any(z[1] != 0 for z in (noncommuting, commuting, computed, closed)):
            reject(f"level {level}: trace result is not real")
        if noncommuting[0] - commuting[0] != computed[0]:
            reject(f"level {level}: computed defect does not equal trace difference")
        if computed != (expected, Fraction(0)) or closed != (expected, Fraction(0)):
            reject(f"level {level}: exact defect does not match closed form")
        if item.get("exact_match") is not True:
            reject(f"level {level}: report did not mark exact match")
        checked.append({
            "level": level,
            "vertices": vertices,
            "hilbert_dimension": dimension,
            "computed_defect": f"{expected.numerator}/{expected.denominator}",
            "closed_form_match": True,
        })
    return checked


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()

    report_bytes = args.report.read_bytes()
    report = json.loads(report_bytes)
    if not isinstance(report, dict):
        reject("input report is not an object")
    levels = validate(report)

    repository = os.environ.get("GITHUB_REPOSITORY", "RFT-SIRM/Evgeny-Theorem")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    run_url = os.environ.get("GITHUB_SERVER_URL", "https://github.com").rstrip("/") + f"/{repository}/actions/runs/{run_id}"
    source_commit = os.environ.get("SIRM_SOURCE_COMMIT", os.environ.get("GITHUB_SHA", ""))
    tested_sha = os.environ.get("GITHUB_SHA", source_commit)
    if not run_id or len(source_commit) != 40 or len(tested_sha) != 40:
        reject("workflow run ID or commit SHA is missing")

    record = {
        "schema": "https://github.com/RFT-SIRM/Evgeny-Theorem/blob/main/docs/SIRM_EVIDENCE_RECORD.md#record-v1",
        "record_type": "SIRM_EVIDENCE_RECORD",
        "record_status": "VERIFIED",
        "evidence_class": "EXACT_COMPUTATION",
        "title": "Evgeny's H4 trace-defect identity — finite exact-computation check",
        "subject": {
            "repository": repository,
            "source_commit_sha": source_commit,
            "tested_workflow_sha": tested_sha,
            "branch": os.environ.get("GITHUB_HEAD_REF") or os.environ.get("GITHUB_REF_NAME", ""),
        },
        "claim_scope": {
            "statement": "For the specified exact rational angle, the computed trace difference equals the closed-form H4 defect at Sierpinski-gasket levels 1, 2, and 3.",
            "formula": "Delta_m(H^4, theta) = -16 * (3^(m-1) + 1) * sin(theta/2)^2",
            "exact_parameters": {
                "cos_theta_over_2": "4/5",
                "sin_theta_over_2": "3/5",
                "scalar_field": "Q(i)",
            },
            "verified_instances": levels,
        },
        "execution": {
            "sirm_studio": {"version": report["studio"]["version"], "status": "READY"},
            "sirm_core": {"status": report["studio"]["core_status"]},
            "arithion": {
                "version": report["studio"]["arithion"]["version"],
                "commit": report["studio"]["arithion"]["commit"],
            },
            "operation_count": report["operation_count"],
            "created_utc": report["created_utc"],
        },
        "provenance": {
            "workflow": os.environ.get("GITHUB_WORKFLOW", "Tests"),
            "workflow_run_id": run_id,
            "workflow_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", "1"),
            "workflow_run_url": run_url,
            "event": os.environ.get("GITHUB_EVENT_NAME", "pull_request"),
        },
        "report": {
            "file": "sirm-studio-h4-report.json",
            "sha256": hashlib.sha256(report_bytes).hexdigest(),
        },
        "checks": [
            "SIRM-Studio health READY",
            "SIRM-Core health READY",
            "pinned ARITHION version and commit",
            "exact Q(i) computation at levels 1, 2, and 3",
            "noncommuting minus commuting trace equals the reported defect",
            "each computed defect equals the exact closed-form value",
        ],
        "limitations": [
            "This record attests only to the listed finite graph instances and exact rational angle.",
            "The evidence class is EXACT_COMPUTATION, not KERNEL_CHECKED.",
            "This record does not prove the universal all-level, all-angle theorem; the Lean proof remains the authority for that theorem.",
            "The GitHub artifact attestation authenticates workflow provenance and record integrity; it is not an independent mathematical review or government certification.",
        ],
        "cryptographic_attestation": {
            "provider": "GitHub Actions artifact attestation using Sigstore",
            "subject": "This JSON evidence record",
            "meaning": "Authenticates the workflow provenance and binds the record bytes to the repository workflow run; it does not elevate the mathematical evidence class.",
        },
    }

    args.output.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(record, ensure_ascii=False, sort_keys=True, indent=2).encode("utf-8") + b"\n"
    args.output.write_bytes(encoded)
    record_digest = hashlib.sha256(encoded).hexdigest()

    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary_path:
        rows = "\n".join(
            f"| {item['level']} | {item['vertices']} | {item['hilbert_dimension']} | {item['computed_defect']} | PASS |"
            for item in levels
        )
        with open(summary_path, "a", encoding="utf-8") as summary:
            summary.write("## SIRM evidence record\n\n")
            summary.write("Record status: VERIFIED  \n")
            summary.write("Evidence class: EXACT_COMPUTATION  \n")
            summary.write(f"Source commit: {source_commit}  \n")
            summary.write(f"Record SHA-256: {record_digest}  \n\n")
            summary.write("| Level | Vertices | Dimension | Exact defect | Result |\n|---:|---:|---:|---:|---|\n")
            summary.write(rows + "\n\n")
            summary.write("This record covers only the listed finite instances and exact angle; it does not replace the universal Lean theorem.\n")

    print(f"SIRM evidence record: VERIFIED ({record_digest})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
