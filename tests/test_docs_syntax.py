"""Syntax checks for the main documents: balanced fences and math, consistent tables, live links."""
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
DOCS = [
    "README.md",
    "AI_READING_GUIDE.md",
    "docs/SG_SIMPLEX_H4_PROOF.md",
    "docs/LEAN_HANDOFF.md",
    "docs/FOR_EVERYONE.md",
    "docs/FOR_EVERYONE.ru.md",
    "formalization/README.md",
]


def _text(name):
    return (ROOT / name).read_text(encoding="utf-8")


def _strip_code(text):
    out, fenced = [], False
    for line in text.split("\n"):
        if line.strip().startswith("```"):
            fenced = not fenced
            continue
        if not fenced:
            out.append(line)
    return out


@pytest.mark.parametrize("name", DOCS)
def test_code_fences_are_balanced(name):
    fences = [l for l in _text(name).split("\n") if l.strip().startswith("```")]
    assert len(fences) % 2 == 0


@pytest.mark.parametrize("name", DOCS)
def test_display_math_is_balanced(name):
    lines = _strip_code(_text(name))
    assert sum(1 for l in lines if l.strip() == "$$") % 2 == 0


@pytest.mark.parametrize("name", DOCS)
def test_inline_math_is_balanced_per_paragraph(name):
    paragraph, bad = [], []
    for line in _strip_code(_text(name)) + [""]:
        if line.strip() == "":
            para = " ".join(paragraph)
            para = re.sub(r"\$\$.*?\$\$", "", para)
            if len(re.findall(r"(?<!\\)\$", para)) % 2:
                bad.append(para[:80])
            paragraph = []
        else:
            paragraph.append(line)
    assert not bad, bad


@pytest.mark.parametrize("name", DOCS)
def test_tables_have_consistent_columns(name):
    table, bad = [], []
    for line in _strip_code(_text(name)) + [""]:
        if line.strip().startswith("|"):
            table.append(len(re.findall(r"(?<!\\)\|", line)))
        else:
            if table and len(set(table)) != 1:
                bad.append(table)
            table = []
    assert not bad, bad


@pytest.mark.parametrize("name", DOCS)
def test_relative_links_resolve(name):
    base = (ROOT / name).parent
    missing = []
    for target in re.findall(r"\]\(([^)\s]+)\)", "\n".join(_strip_code(_text(name)))):
        if re.match(r"^(https?:|mailto:|#)", target):
            continue
        path = target.split("#")[0]
        if path and not (base / path).exists():
            missing.append(target)
    assert not missing, missing


def test_no_macros_that_github_does_not_render():
    forbidden = ["\\operatorname", "\\DeclareMathOperator", "\\newcommand", "\\def "]
    bad = []
    for name in DOCS:
        text = "\n".join(_strip_code(_text(name)))
        for macro in forbidden:
            if macro in text:
                bad.append((name, macro))
    assert not bad, bad


def test_no_stale_open_boundary_statements():
    stale = ["not yet a Lean theorem", "neither is a Lean theorem", "пока не теорема Lean"]
    bad = []
    for name in DOCS:
        text = _text(name)
        for phrase in stale:
            if phrase in text:
                bad.append((name, phrase))
    assert not bad, bad
