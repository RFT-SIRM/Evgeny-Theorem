from fractions import Fraction

import pytest

from computational import sg_simplex_h4_general_axes as ga
from computational.sg_simplex_h4_exact_certificate import n_diff


def shifted(a, b):
    return lambda k: ga.AXIS_POOL[(a * k + b) % len(ga.AXIS_POOL)]


@pytest.mark.parametrize("d,m", [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1)])
def test_default_assignment(d, m):
    assert ga.certify(d, m) == 9


@pytest.mark.parametrize("a,b", [(1, 0), (3, 1), (9, 5), (4, 2)])
def test_other_axis_assignments(a, b):
    assert ga.certify(3, 2, shifted(a, b)) == 9
    assert ga.certify(2, 2, shifted(a, b)) == 9


def test_all_cells_with_the_control_axis_give_zero_defect():
    same = lambda k: ga.CONTROL_AXIS
    assert ga.closed_form(3, 2, Fraction(1, 2), same) == 0
    assert ga.certify(3, 1, same) == 9


def test_orthogonal_cyclic_axes_recover_n_diff_formula():
    xyz = lambda k: ga.AXIS_POOL[k % 3]
    for d in (2, 3, 4):
        for m in (1, 2):
            _, s = ga._node(Fraction(1, 2))
            expected = -16 * (n_diff(d) - 1) * (d + 1) ** (m - 1) * s * s
            assert ga.closed_form(d, m, Fraction(1, 2), xyz) == expected


def test_certificate_detects_a_wrong_formula(monkeypatch):
    real = ga.closed_form
    monkeypatch.setattr(ga, "closed_form", lambda *a: real(*a) + 1)
    with pytest.raises(AssertionError):
        ga.certify(3, 1)
