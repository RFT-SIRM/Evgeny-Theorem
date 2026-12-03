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
    original = bl.weights

    def altered(d, typ):
        w0, w1, w3 = original(d, typ)
        if (d, typ) == (2, "G"):
            w0 = dict(w0)
            w0[(0, 1)] += 1
        return w0, w1, w3

    monkeypatch.setattr(bl, "weights", altered)
    with pytest.raises(AssertionError):
        bl.certify(2, 3)  # the type G first occurs at level 3


MEASURED = {
    3: {
        "I": ((-72, 2940, 2940, 2940, 2940, 2580), (264, -132, -132, -132, -132, 24), 132),
        "E0": ((-72, 2940, 2940, 3876, 3876, 2544), (300, -150, -150, -150, -150, 24), 150),
        "E1": ((-72, 3876, 3876, 2940, 2940, 2544), (300, -150, -150, -150, -150, 24), 150),
        "G": ((-72, 3876, 3876, 3876, 3876, 2508), (336, -168, -168, -168, -168, 24), 168),
        "L": ((-84, 3876, 3876, 3876, 3876, 2508), (336, -168, -168, -168, -168, 24), 168),
    },
    2: {
        "I": ((-12, 1596, 1596), (96, -96, -96), 96),
        "E0": ((-12, 1596, 2052), (108, -108, -108), 108),
        "E1": ((-12, 2052, 1596), (108, -108, -108), 108),
        "G": ((-12, 2052, 2052), (120, -120, -120), 120),
        "L": ((-24, 2052, 2052), (120, -120, -120), 120),
    },
}


@pytest.mark.parametrize("d", [2, 3])
def test_weight_formulas_reproduce_the_measured_tables(d):
    for typ, (a0, a1, b3) in MEASURED[d].items():
        w0, w1, w3 = bl.weights(d, typ)
        assert list(w0.values()) == list(a0)
        assert list(w1.values()) == list(a1)
        assert set(w3.values()) == {b3}


def test_weight_formulas_for_dimension_four_and_five():
    # class values measured on SG_4 and SG_5 (g01, S0 = g0j, S1 = g1j, R = rung pairs)
    measured = {
        (4, "I"): (-180, 4668, 4668, 4680, 504, -168, 24, 168),
        (4, "E0"): (-180, 4668, 6252, 4632, 576, -192, 24, 192),
        (4, "L"): (-192, 6252, 6252, 4584, 648, -216, 24, 216),
        (4, "G"): (-180, 6252, 6252, 4584, 648, -216, 24, 216),
        (5, "I"): (-336, 6780, 6780, 7332, 816, -204, 24, 204),
        (5, "E0"): (-336, 6780, 9180, 7272, 936, -234, 24, 234),
        (5, "L"): (-348, 9180, 9180, 7212, 1056, -264, 24, 264),
    }
    for (d, typ), (g01, s0, s1, rr, f01, fs, fr, b3) in measured.items():
        w0, w1, w3 = bl.weights(d, typ)
        assert (w0[(0, 1)], w0[(0, 2)], w0[(1, 2)], w0[(2, 3)]) == (g01, s0, s1, rr)
        assert (w1[(0, 1)], w1[(0, 2)], w1[(2, 3)]) == (f01, fs, fr)
        assert w3[(0, 1, 2)] == b3


@pytest.mark.parametrize("d,m", [(4, 1), (5, 1)])
def test_block_law_in_higher_dimensions(d, m):
    assert bl.certify(d, m) == 13


def test_zero_defect_when_all_axes_equal_the_control_axis():
    same = lambda k: bl.CONTROL_AXIS
    for d in (2, 4):
        assert bl.closed_form(d, 3, Fraction(1, 2), same) == 0
