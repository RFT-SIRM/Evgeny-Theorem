"""Graph-theoretic side of the type rule of the H6 block law.

For a level-one block b of ``SG_d(m)`` write v_0, v_1 for its corners 0 and 1 and m_01 for
the common vertex of its cells 0 and 1, so that the designated edges D_0 = (v_0, m_01) and
D_1 = (m_01, v_1) form a path. ``block_data`` returns

    (deg v_0, deg v_1, c6),

where c6 is the number of simple 6-cycles of the graph that contain this path and leave the
block (the 6-cycles inside the block itself are not counted). The type of
the block in ``sg_simplex_h6_block_law.block_type`` is a function of this triple:

    I   (d,  d,  0)    the whole graph (m = 1)
    E0  (d, 2d,  0)    corner 0 is a corner of the graph, corner 1 is glued
    E1  (2d, d,  0)
    G   (2d, 2d, 0)
    L   (2d, 2d, 1)    exactly one 6-cycle passes through the path v_0 m_01 v_1

The 6-cycle for type L is the cycle around the hole of the level-two block: it enters the
block at its corner 0, leaves at its corner 1 through the path v_0 m_01 v_1 (which carries the
rotations of cells 0 and 1) and closes through the two sibling blocks at positions 0 and 1,
whose paths contain no rotated edge.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from computational.sg_simplex_h6_block_law import block_type
from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def _adjacency(edges, n):
    adj = {i: set() for i in range(n)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def _paths_of_length(adj, start, end, length, forbidden):
    """Number of simple paths start -> end with `length` edges avoiding `forbidden`."""
    count = 0

    def go(v, used, remaining):
        nonlocal count
        if remaining == 0:
            if v == end:
                count += 1
            return
        for w in adj[v]:
            if w in used or w in forbidden:
                continue
            if w == end and remaining != 1:
                continue
            go(w, used | {w}, remaining - 1)

    go(start, {start}, length)
    return count


def block_data(d: int, m: int, b: int, graph=None):
    verts, edges, cells = graph or sg_simplex_graph_with_cells(d, m)
    r = d + 1
    block = cells[r * b : r * b + r]
    sets = [set(c) for c in block]
    others0 = set().union(*sets[1:])
    others1 = set().union(*(sets[i] for i in range(r) if i != 1))
    (v0,) = sets[0] - others0
    (v1,) = sets[1] - others1
    (m01,) = sets[0] & sets[1]
    adj = _adjacency(edges, len(verts))
    assert v0 in adj[m01] and v1 in adj[m01]
    # 6-cycles through v0 - m01 - v1: simple paths v1 -> v0 of length 4 avoiding m01;
    # those using only vertices of the block belong to the block itself and are removed.
    block_vertices = set().union(*sets)
    outside = set(range(len(verts))) - block_vertices
    total = _paths_of_length(adj, v1, v0, 4, {m01})
    inside = _paths_of_length(adj, v1, v0, 4, {m01} | outside)
    return len(adj[v0]), len(adj[v1]), total - inside


def expected(d: int, typ: str):
    return {
        "I": (d, d, 0),
        "E0": (d, 2 * d, 0),
        "E1": (2 * d, d, 0),
        "G": (2 * d, 2 * d, 0),
        "L": (2 * d, 2 * d, 1),
    }[typ]


def check(d: int, m: int) -> int:
    """Check that the data of every level-one block agrees with its type."""
    graph = sg_simplex_graph_with_cells(d, m)
    r = d + 1
    for b in range(r ** (m - 1)):
        assert block_data(d, m, b, graph) == expected(d, block_type(d, m, b)), (d, m, b)
    return r ** (m - 1)


if __name__ == "__main__":
    for d, levels in ((2, (1, 2, 3, 4)), (3, (1, 2, 3)), (4, (1, 2, 3)), (5, (1, 2))):
        for m in levels:
            print(f"d={d} m={m}: type rule holds for {check(d, m)} blocks")
