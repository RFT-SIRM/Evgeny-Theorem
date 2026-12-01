from itertools import combinations

import pytest

from graph.sg_graph import sg_tree_graph_with_faces
from graph.sg_simplex_graph import (
    n_cells,
    n_edges,
    n_vertices,
    sg_simplex_graph_with_cells,
)

CASES = [(1, m) for m in range(0, 6)] + [(2, m) for m in range(0, 5)] + [
    (3, m) for m in range(0, 4)
] + [(4, m) for m in range(0, 3)]


@pytest.mark.parametrize("d,m", CASES)
def test_counts_match_closed_forms(d, m):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    assert len(V) == n_vertices(d, m)
    assert len(E) == n_edges(d, m)
    assert len(cells) == n_cells(d, m)


@pytest.mark.parametrize("d,m", CASES)
def test_vertex_numerators_sum_to_power_of_two(d, m):
    V, _, _ = sg_simplex_graph_with_cells(d, m)
    assert all(sum(p) == 2**m and min(p) >= 0 for p in V)
    assert len(set(V)) == len(V)


@pytest.mark.parametrize("d,m", CASES)
def test_cells_partition_the_edges(d, m):
    _, E, cells = sg_simplex_graph_with_cells(d, m)
    edge_set = set(E)
    seen = set()
    for cell in cells:
        assert len(set(cell)) == d + 1
        for a, b in combinations(cell, 2):
            e = (min(a, b), max(a, b))
            assert e in edge_set
            assert e not in seen
            seen.add(e)
    assert seen == edge_set


@pytest.mark.parametrize("d,m", [(2, 2), (3, 1), (3, 2), (4, 1)])
def test_degrees_and_connectivity(d, m):
    V, E, _ = sg_simplex_graph_with_cells(d, m)
    deg = [0] * len(V)
    adj = {i: [] for i in range(len(V))}
    for a, b in E:
        deg[a] += 1
        deg[b] += 1
        adj[a].append(b)
        adj[b].append(a)
    corners = {i for i, p in enumerate(V) if max(p) == 2**m}
    assert len(corners) == d + 1
    for i, g in enumerate(deg):
        assert g == (d if i in corners else 2 * d)
    stack, seen = [0], {0}
    while stack:
        for w in adj[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    assert len(seen) == len(V)


@pytest.mark.parametrize("m", range(1, 7))
def test_dimension_two_reproduces_the_triangle_graph(m):
    V0, E0, F0 = sg_tree_graph_with_faces(m)
    V, E, cells = sg_simplex_graph_with_cells(2, m)
    assert sorted(map(tuple, E0)) == E
    assert [tuple(f) for f in F0] == cells
    for (x, y), p in zip(V0, V):
        assert abs(x - p[1] / 2**m) < 1e-9
        assert abs(y - p[2] / 2**m) < 1e-9


def test_tetrahedron_first_level():
    V, E, cells = sg_simplex_graph_with_cells(3, 1)
    assert (len(V), len(E), len(cells)) == (10, 24, 4)


def test_tetrahedron_level_one_midpoints_form_an_octahedron():
    V, E, _ = sg_simplex_graph_with_cells(3, 1)
    mids = [i for i, p in enumerate(V) if max(p) < 2]
    assert len(mids) == 6
    inner = [(a, b) for a, b in E if a in mids and b in mids]
    assert len(inner) == 12
    deg = {i: 0 for i in mids}
    for a, b in inner:
        deg[a] += 1
        deg[b] += 1
    assert set(deg.values()) == {4}
    adj = {i: set() for i in mids}
    for a, b in inner:
        adj[a].add(b)
        adj[b].add(a)
    for i in mids:
        non_neighbours = set(mids) - adj[i] - {i}
        assert len(non_neighbours) == 1
