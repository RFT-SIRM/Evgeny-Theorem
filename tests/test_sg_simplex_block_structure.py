"""Structural facts about level-one blocks used in docs/SG_SIMPLEX_H4_PROOF.md."""

from itertools import combinations

import pytest

from graph.sg_simplex_graph import sg_simplex_graph_with_cells

CASES = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2), (4, 3), (5, 2)]


def blocks_of(d, m):
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    size = d + 1
    return verts, edges, cells, [cells[size * b : size * (b + 1)] for b in range(size ** (m - 1))]


def local_labels(block):
    """Corners v_i (the vertex of cell i lying in no other cell of the block) and
    midpoints m_ij (the common vertex of cells i and j)."""
    size = len(block)
    sets = [set(c) for c in block]
    corner, mid = {}, {}
    for i in range(size):
        others = set().union(*(sets[j] for j in range(size) if j != i))
        only = sets[i] - others
        assert len(only) == 1
        corner[i] = next(iter(only))
    for i, j in combinations(range(size), 2):
        common = sets[i] & sets[j]
        assert len(common) == 1
        mid[(i, j)] = next(iter(common))
    return corner, mid


@pytest.mark.parametrize("d,m", CASES)
def test_blocks_are_level_one_graphs(d, m):
    _, _, _, blocks = blocks_of(d, m)
    for block in blocks:
        corner, mid = local_labels(block)
        for i, cell in enumerate(block):
            expected = {corner[i]} | {mid[tuple(sorted((i, j)))] for j in range(d + 1) if j != i}
            assert set(cell) == expected


@pytest.mark.parametrize("d,m", CASES)
def test_distinct_blocks_share_at_most_one_vertex_and_it_is_a_corner_of_both(d, m):
    _, _, _, blocks = blocks_of(d, m)
    data = []
    for block in blocks:
        corner, _ = local_labels(block)
        data.append((set().union(*map(set, block)), set(corner.values())))
    for (va, ca), (vb, cb) in combinations(data, 2):
        shared = va & vb
        assert len(shared) <= 1
        assert shared <= ca and shared <= cb


@pytest.mark.parametrize("d,m", CASES)
def test_corners_of_a_block_are_pairwise_non_adjacent(d, m):
    _, edges, _, blocks = blocks_of(d, m)
    edge_set = set(edges)
    for block in blocks:
        corner, _ = local_labels(block)
        for a, b in combinations(corner.values(), 2):
            assert (min(a, b), max(a, b)) not in edge_set


@pytest.mark.parametrize("d,m", CASES)
def test_designated_edges_follow_the_same_pattern_in_every_block(d, m):
    # D_0 = (v_0, m_01), D_1 = (m_01, v_1), D_i = (m_0i, m_1i) for i >= 2.
    _, _, _, blocks = blocks_of(d, m)
    for block in blocks:
        corner, mid = local_labels(block)
        for i, cell in enumerate(block):
            if i == 0:
                expected = (corner[0], mid[(0, 1)])
            elif i == 1:
                expected = (mid[(0, 1)], corner[1])
            else:
                expected = (mid[(0, i)], mid[(1, i)])
            assert (cell[0], cell[1]) == expected


@pytest.mark.parametrize("d", [7, 8, 9])
def test_local_classification_in_higher_dimensions(d):
    from computational.sg_simplex_h4_cycle_expansion import check_classification

    stats = check_classification(d, 1)
    n = d + 1
    assert stats["two_flux_pairs"] == n * (n - 1) // 2 - 1
