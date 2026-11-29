from computational.higher_moment_multiedge_cubic import (
    exact_cubic_trace_check,
    oriented_triangle_inventory,
)


def test_oriented_triangle_inventory_levels_one_to_eight():
    for m in range(1, 9):
        faces, directed, _, cycles = oriented_triangle_inventory(m)
        assert len(faces) == 3**m
        assert len(directed) == 3 * 3**m
        assert sum(c["kind"] == "up" for c in cycles) == 3**m
        assert sum(c["kind"] == "down" for c in cycles) == 3 ** (m - 1)
        assert len(cycles) == 4 * 3 ** (m - 1)


def test_exact_rational_cubic_trace_cycle_formula_levels_one_to_three():
    for m in range(1, 4):
        exact_cubic_trace_check(m)
