import itertools

import pytest

from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def _blocks(d, m):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    n = d + 1
    blocks = []
    for b in range(len(cells) // n):
        block_cells = cells[n * b:n * b + n]
        verts = {v for cell in block_cells for v in cell}
        blocks.append((block_cells, verts))
    return V, E, cells, blocks


def _unit(n, i):
    return tuple(1 if k == i else 0 for k in range(n))


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (3, 2), (3, 3), (1, 3)])
def test_blocks_are_even_shifts_of_the_level_one_simplex_graph(d, m):
    V, E, cells, blocks = _blocks(d, m)
    n = d + 1
    for b, (block_cells, verts) in enumerate(blocks):
        P = tuple(min(V[v][k] for v in verts) for k in range(n))
        assert all(c % 2 == 0 for c in P)
        expected = {
            tuple(P[k] + _unit(n, i)[k] + _unit(n, j)[k] for k in range(n))
            for i in range(n)
            for j in range(i, n)
        }
        assert {V[v] for v in verts} == expected
        for i, cell in enumerate(block_cells):
            cell_coords = [V[v] for v in cell]
            assert cell_coords == [
                tuple(P[k] + _unit(n, i)[k] + _unit(n, j)[k] for k in range(n)) for j in range(n)
            ]


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (3, 2), (3, 3), (1, 3)])
def test_fact1_two_blocks_share_at_most_one_vertex_a_corner_of_both(d, m):
    V, E, cells, blocks = _blocks(d, m)
    n = d + 1

    def corners(verts):
        P = tuple(min(V[v][k] for v in verts) for k in range(n))
        return {tuple(P[k] + 2 * _unit(n, i)[k] for k in range(n)) for i in range(n)}

    for (c1, v1), (c2, v2) in itertools.combinations(blocks, 2):
        shared = v1 & v2
        assert len(shared) <= 1
        for s in shared:
            assert V[s] in corners(v1) and V[s] in corners(v2)


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (3, 2), (3, 3)])
def test_triangles_and_nondegenerate_four_cycles_lie_in_one_block(d, m):
    V, E, cells, blocks = _blocks(d, m)
    adj = {v: set() for v in range(len(V))}
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)
    edge_block = {}
    for b, (block_cells, verts) in enumerate(blocks):
        for cell in block_cells:
            for u, v in itertools.combinations(cell, 2):
                key = frozenset((u, v))
                assert key not in edge_block
                edge_block[key] = b
    assert set(edge_block) == {frozenset(e) for e in E}
    for x in adj:
        for y, z in itertools.combinations(sorted(adj[x]), 2):
            if z in adj[y]:
                assert edge_block[frozenset((x, y))] == edge_block[frozenset((y, z))]
                assert edge_block[frozenset((y, z))] == edge_block[frozenset((z, x))]
    for x in adj:
        for z in adj:
            if x >= z:
                continue
            common = sorted(adj[x] & adj[z])
            for y, w in itertools.combinations(common, 2):
                labels = {
                    edge_block[frozenset((x, y))],
                    edge_block[frozenset((y, z))],
                    edge_block[frozenset((z, w))],
                    edge_block[frozenset((w, x))],
                }
                assert len(labels) == 1
