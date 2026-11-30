from fractions import Fraction

import pytest

from computational import multiedge_p4_exact_certificate as cert


def test_level_one_exact_identity_on_full_grid():
    assert cert.certify_level(1) == 9**3


@pytest.mark.slow
def test_level_two_exact_identity_on_full_grid():
    assert cert.certify_level(2) == 9**3


def test_single_point_level_three_scaling():
    cs = [cert._node(Fraction(1, 2)), cert._node(Fraction(2)), cert._node(Fraction(-3))]
    p = cert.predicted_p(cs)
    for m in (1, 2, 3):
        delta = cert.trace_h4(m, cs, False) - cert.trace_h4(m, cs, True)
        assert delta == 3 ** (m - 1) * p


def test_certificate_detects_a_wrong_coefficient(monkeypatch):
    wrong = dict(cert.MODES)
    wrong[(1, 1, 1)] = (72, -23)
    monkeypatch.setattr(cert, "MODES", wrong)
    with pytest.raises(AssertionError):
        cert.certify_level(1)
