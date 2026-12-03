from fractions import Fraction

import pytest

from computational import sg_simplex_h4_all_edges_level_one as al
from computational import sg_simplex_h4_exact_certificate as cert
from computational.sg_simplex_h4_general_axes import AXIS_POOL

XYZ = lambda k: AXIS_POOL[k % 3]


def shifted(a, b):
    return lambda k: AXIS_POOL[(a * k + b) % len(AXIS_POOL)]


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize("a,b", [(7, 3), (3, 1), (9, 5), (4, 2)])
def test_level_one_law_for_rational_axes(d, a, b):
    assert al.certify(d, shifted(a, b)) == 9


@pytest.mark.parametrize("d", [2, 3])
def test_law_reproduces_the_orthogonal_axis_tables(d):
    # docs/SG3D_H4_DEFECT.md: model all, axes X, Y, Z by k mod 3, level one.
    for node in cert.NODES:
        t = Fraction(*node)
        assert al.closed_form(d, t, XYZ) == cert.closed_form(d, 1, "all", node)


@pytest.mark.parametrize("d", [2, 3])
def test_no_defect_when_all_axes_equal_the_control_axis(d):
    same = lambda k: al.CONTROL_AXIS
    for t in al.NODE_VALUES:
        assert al.closed_form(d, t, same) == 0


def test_constants_cancel_the_gram_terms_at_equal_axes():
    for d, tab in al.TABLES.items():
        pairs = (d + 1) * d // 2
        for const, plist, q in tab["cos"]:
            assert len(plist) == pairs
            assert const + sum(plist) + (3 * q if d == 3 else 0) == 0


def test_certificate_detects_a_wrong_coefficient(monkeypatch):
    bad = {d: {"cos": list(t["cos"]), "sin": list(t["sin"])} for d, t in al.TABLES.items()}
    const, plist, q = bad[3]["cos"][2]
    bad[3]["cos"][2] = (const, plist, q + 1)
    monkeypatch.setattr(al, "TABLES", bad)
    with pytest.raises(AssertionError):
        al.certify(3)
