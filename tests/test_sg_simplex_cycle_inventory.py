import pytest

from computational import sg_simplex_cycle_inventory as inv


@pytest.mark.parametrize(
    "d,m",
    [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (6, 1), (7, 1)],
)
def test_counts_match_formulas(d, m):
    assert inv.inventory(d, m) == inv.formulas(d, m)


def test_tetrahedron_level_one_numbers():
    got = inv.inventory(3, 1)
    assert got == {
        "triangles_inside": 16,
        "triangles_crossing": 4,
        "four_cycles_inside": 12,
        "four_cycles_crossing": 27,
    }


def test_planar_graph_has_no_inside_four_cycles():
    assert inv.inventory(2, 2)["four_cycles_inside"] == 0
