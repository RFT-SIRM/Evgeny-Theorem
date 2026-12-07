import numpy as np
import pytest


def _random_case(n, seed):
    rng = np.random.default_rng(seed)
    d = rng.normal(size=n) + 1j * rng.normal(size=n)
    a = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    np.fill_diagonal(a, 0)
    return d, a


@pytest.mark.parametrize("n,seed", [(3, 0), (5, 1), (8, 2)])
def test_trace_of_fourth_power_decomposition(n, seed):
    d, a = _random_case(n, seed)
    dm = np.diag(d)
    h = dm - a
    lhs = np.trace(np.linalg.matrix_power(h, 4))
    rhs = (
        np.sum(d**4)
        + 4 * np.trace(dm @ dm @ a @ a)
        + 2 * np.trace(dm @ a @ dm @ a)
        - 4 * np.trace(dm @ a @ a @ a)
        + np.trace(np.linalg.matrix_power(a, 4))
    )
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))


@pytest.mark.parametrize("n,seed", [(3, 3), (6, 4)])
def test_middle_terms_as_entry_sums(n, seed):
    d, a = _random_case(n, seed)
    dm = np.diag(d)
    s1 = sum(d[i] * d[i] * sum(a[i, j] * a[j, i] for j in range(n)) for i in range(n))
    s2 = sum(d[i] * d[j] * a[i, j] * a[j, i] for i in range(n) for j in range(n))
    assert abs(np.trace(dm @ dm @ a @ a) - s1) < 1e-9
    assert abs(np.trace(dm @ a @ dm @ a) - s2) < 1e-9


def test_cube_term_vanishes_for_zero_diagonal():
    d, a = _random_case(6, 5)
    dm = np.diag(d)
    assert abs(np.trace(dm @ dm @ dm @ a)) < 1e-10
