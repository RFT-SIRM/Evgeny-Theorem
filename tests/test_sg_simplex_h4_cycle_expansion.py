import math

import pytest

from computational import sg_simplex_h4_cycle_expansion as exp


@pytest.mark.parametrize(
    "d,m",
    [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (6, 1)],
)
def test_classification_and_pair_correspondence(d, m):
    stats = exp.check_classification(d, m)
    n = d + 1
    assert stats["two_flux_pairs"] == n ** (m - 1) * (n * (n - 1) // 2 - 1)


@pytest.mark.parametrize("d,m", [(2, 2), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)])
@pytest.mark.parametrize("theta", [0.4, 1.3, 2.9])
def test_expansion_equals_closed_form(d, m, theta):
    assert math.isclose(
        exp.expansion_defect(d, m, theta), exp.closed_form(d, m, theta), rel_tol=1e-9, abs_tol=1e-9
    )


def test_tetrahedron_level_one_has_five_two_flux_four_cycles():
    stats = exp.check_classification(3, 1)
    assert stats[("4-cycle", 2)] == 5
    assert stats[("triangle", 1)] == 10 and stats[("triangle", 0)] == 10
