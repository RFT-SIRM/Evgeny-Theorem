import random

import pytest

from computational import multiedge_p8_exact_certificate as cert


def test_nodes_are_distinct_and_enough_for_degree_eight():
    assert len(set(cert.NODES)) == 17


def test_levels_two_to_five_exact_spot_checks():
    rng = random.Random(8)
    for m in (2, 3, 4, 5):
        for _ in range(3):
            nodes = [rng.choice(cert.NODES) for _ in range(3)]
            delta = cert.trace_h8(m, nodes, False) - cert.trace_h8(m, nodes, True)
            assert delta == cert.predicted_delta8(m, nodes)


@pytest.mark.slow
def test_level_two_exact_identity_on_full_grid():
    assert cert.certify_level(2) == 17**3


def test_certificate_detects_a_wrong_coefficient(monkeypatch):
    wrong = dict(cert.HALF_MODES)
    key = (2, 2, 2) if (2, 2, 2) in wrong else next(iter(wrong))
    (ar, ai), b = wrong[key]
    wrong[key] = ((ar + 1, ai), b)
    monkeypatch.setattr(cert, "HALF_MODES", wrong)
    with pytest.raises(AssertionError):
        cert.certify_level(2)
