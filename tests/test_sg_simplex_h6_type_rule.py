import pytest

from computational import sg_simplex_h6_block_law as bl
from computational import sg_simplex_h6_type_rule as tr


@pytest.mark.parametrize(
    "d,m", [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)]
)
def test_block_type_is_a_function_of_corner_degrees_and_outside_six_cycles(d, m):
    assert tr.check(d, m) == (d + 1) ** (m - 1)


@pytest.mark.parametrize("d", [2, 3, 4, 5, 6])
def test_hole_cycle_gives_the_minus_twelve_of_type_l(d):
    # One cross-block 6-cycle with holonomy U_0 U_1 contributes 12 Re Tr W = 24 s^2 (1 - g01)
    # to Delta_6 = 2 a0 s^2 + ..., that is 12 (1 - g01) = -12 (g01 - 1) to a0.
    cycles = 1
    w_l = bl.weights(d, "L")[0][(0, 1)]
    w_g = bl.weights(d, "G")[0][(0, 1)]
    assert w_l - w_g == -12 * cycles


def test_only_type_l_has_an_outside_six_cycle():
    for d, m in ((2, 3), (3, 3)):
        graph = tr.sg_simplex_graph_with_cells(d, m)
        for b in range((d + 1) ** (m - 1)):
            outside = tr.block_data(d, m, b, graph)[2]
            assert outside == (1 if bl.block_type(d, m, b) == "L" else 0)
