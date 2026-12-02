from fractions import Fraction

import pytest

from computational import sg_simplex_h6_block_law as bl
from computational import sg_simplex_h6_exact_certificate as cert
from computational.sg_simplex_h4_general_axes import AXIS_POOL

XYZ = lambda k: AXIS_POOL[k % 3]


@pytest.mark.parametrize("d,m", [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)])
def test_block_law_matches_exact_trace_for_rational_axes(d, m):
    assert bl.certify(d, m) == 13


@pytest.mark.parametrize("a,b", [(3, 1), (9, 5)])
def test_block_law_for_other_axis_assignments(a, b):
    assert bl.certify(2, 3, lambda k: AXIS_POOL[(a * k + b) % len(AXIS_POOL)]) == 13


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (3, 4)])
def test_block_law_reproduces_the_orthogonal_axis_tables(d, m):
    for node in cert.NODES:
        t = Fraction(*node)
        assert bl.closed_form(d, m, t, XYZ) == cert.closed_form(d, m, node)


@pytest.mark.parametrize("d", [2, 3, 4, 5])
def test_counts_of_block_types(d):
    r = d + 1
    for m in (2, 3, 4):
        types = [bl.block_type(d, m, b) for b in range(r ** (m - 1))]
        # extreme blocks 0 and 1 are single; the other digits >= 2 (extreme or not) give L.
        assert types.count("E0") == 1 and types.count("E1") == 1
        assert types.count("L") == (r - 2) * r ** (m - 2)
        assert types.count("G") == r ** (m - 1) - 2 - (r - 2) * r ** (m - 2)
        assert "I" not in types


def test_first_level_is_the_isolated_type():
    assert [bl.block_type(d, 1, 0) for d in (2, 3, 4)] == ["I", "I", "I"]


def test_block_law_detects_a_wrong_weight(monkeypatch):
    w0, w1, w3 = bl.WEIGHTS[2]["G"]
    bad = dict(w0)
    bad[(0, 1)] += 1
    monkeypatch.setitem(bl.WEIGHTS[2], "G", (bad, w1, w3))
    with pytest.raises(AssertionError):
        bl.certify(2, 3)  # the type G first occurs at level 3
