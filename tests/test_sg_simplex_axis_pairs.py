from itertools import combinations

import pytest

from computational.sg_simplex_h4_exact_certificate import n_diff

# Values of `diffAxisPairs n 0` for n = 1, ..., 12, printed by `#eval` in
# formalization/EvgenyTheorem/SimplexAxisPairs.lean (n = d + 1).
LEAN_VALUES = [0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48]


def diff_pairs(n, a):
    return sum(1 for i, j in combinations(range(n), 2) if (a + i) % 3 != (a + j) % 3)


@pytest.mark.parametrize("n", range(1, 13))
def test_matches_lean_values_and_n_diff(n):
    assert diff_pairs(n, 0) == LEAN_VALUES[n - 1]
    if n >= 2:
        assert n_diff(n - 1) == LEAN_VALUES[n - 1]


@pytest.mark.parametrize("n", range(1, 30))
def test_independent_of_the_start_of_the_block(n):
    assert {diff_pairs(n, a) for a in range(0, 40)} == {diff_pairs(n, 0)}


def test_first_two_cells_always_differ():
    assert all(a % 3 != (a + 1) % 3 for a in range(100))
