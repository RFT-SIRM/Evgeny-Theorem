from fractions import Fraction

import pytest

from computational import sg_simplex_h6_exact_certificate as cert


@pytest.mark.parametrize("d,m", [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (6, 1)])
def test_closed_form_at_thirteen_nodes(d, m):
    assert cert.certify(d, m) == 13


def test_dimension_two_matches_geometric_orientation_closed_form():
    # docs/MULTIEDGE_COMPARISON.md: Delta_6 = 3^(m-2) A6 + B6 for m >= 2.
    for m in (2, 3):
        for node in cert.NODES:
            na, nb = node
            den = na * na + nb * nb
            c, s = Fraction(nb * nb - na * na, den), Fraction(2 * na * nb, den)
            a6 = -1440 * s**3 + s**2 * (1440 * c - 24528)
            b6 = 96 * s**3 + s**2 * (1824 - 96 * c)
            assert cert.closed_form(2, m, node) == Fraction(3) ** (m - 2) * a6 + b6


def test_level_law_is_affine_in_d_plus_one_to_the_m():
    # x(m + 1) = (d + 1) x(m) + (d) * B_x  for m >= 2, from x(m) = A r^(m-2) + B.
    for d in cert.TABLES:
        r = d + 1
        for m in (2, 3, 4):
            for i, (a, b) in enumerate(zip(cert.coefficients(d, m), cert.coefficients(d, m + 1))):
                _, B = cert.TABLES[d][("a0", "a1", "b3")[i]]
                assert b == r * a - d * B


def test_certificate_detects_a_wrong_coefficient(monkeypatch):
    wrong = {d: dict(t) for d, t in cert.TABLES.items()}
    a, b = wrong[3]["a1"]
    wrong[3]["a1"] = (a + 1, b)
    monkeypatch.setattr(cert, "TABLES", wrong)
    with pytest.raises(AssertionError):
        cert.certify(3, 2)
