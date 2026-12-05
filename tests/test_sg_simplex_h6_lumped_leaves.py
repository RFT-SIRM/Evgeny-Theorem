import numpy as np
import pytest

from computational import sg_simplex_h6_lumped_leaves as ll


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize(
    "p0,p1,q", [(0.5, 0.0, 1.0), (2.5, 1.5, 3.0), (1.0, 3.0, 0.0), (0.0, 0.0, 2.0)]
)
def test_lumped_model_reproduces_the_polynomial_weights_for_real_p(d, p0, p1, q):
    axes = ll.random_axes(d + 1, 100 + d)
    for phi in (0.3, 1.1, 2.2):
        a = ll.lumped_defect(d, phi, axes, p0, p1, q)
        b = ll.formula_defect(d, phi, axes, p0, p1)
        assert abs(a - b) < 1e-6 * max(1.0, abs(b))


def test_the_defect_does_not_depend_on_the_diagonal_entry_of_the_lumped_vertex():
    d = 3
    axes = ll.random_axes(d + 1, 7)
    base = ll.lumped_defect(d, 0.9, axes, 2.0, 1.0, 0.0)
    for q in (1.0, 4.0, 9.0):
        assert abs(ll.lumped_defect(d, 0.9, axes, 2.0, 1.0, q) - base) < 1e-8 * max(1.0, abs(base))


def test_the_defect_is_a_polynomial_of_degree_two_in_p():
    d = 3
    axes = ll.random_axes(d + 1, 11)
    values = [ll.lumped_defect(d, 1.3, axes, p, 0.0, 1.0) for p in (0.0, 0.5, 1.0, 1.5, 2.0, 2.5)]
    third_differences = np.diff(values, n=3)
    assert np.abs(third_differences).max() < 1e-6 * max(1.0, max(abs(v) for v in values))


def test_coefficient_of_p_squared_is_twelve_per_pair_through_the_corner():
    # Delta_6 = 2 a0 s^2 + ...: the p0^2 coefficient of a0 is 12 (g_0j - 1) for each j >= 2.
    d = 3
    axes = ll.random_axes(d + 1, 5)
    phi = 0.8
    f = lambda p: ll.lumped_defect(d, phi, axes, p, 0.0, 1.0)
    second_difference = f(2.0) - 2 * f(1.0) + f(0.0)
    s2 = np.sin(phi) ** 2
    expected = 2 * s2 * 12 * 2 * sum(np.dot(axes[0], axes[j]) - 1 for j in range(2, d + 1))
    assert abs(second_difference - expected) < 1e-6 * max(1.0, abs(expected))
