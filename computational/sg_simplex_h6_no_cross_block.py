"""Closed walks of length at most 6 and the absence of cross-block terms in the H6 defect.

``Tr(H^6)`` is a sum of terms ``Tr(D^a A^b ...)``; the rotations enter only through the closed
walks of the A-factors, of total length at most 6. This module checks, by exhaustive enumeration
on small graphs ``SG_d(m)``, the combinatorial facts used in ``docs/SG3D_H6_NO_CROSS_BLOCK.md``:

1. Every closed walk of length 6 decomposes (by loop erasure) into simple loops of length 2, 3,
   4 or 6. A simple loop of length 3 or 4 lies in one level-one block.
2. A simple loop of length 6 either lies in one block or is a hole 6-cycle: it meets exactly
   three blocks in two edges each, and then only one of these blocks contains designated edges.
3. A closed walk that meets two blocks and is not such a hexagon splits at the glued vertex into
   closed walks, each inside one block.

Level-one blocks are the groups of d + 1 consecutive cells of ``sg_simplex_graph_with_cells``;
the designated edges are (v_0, v_1) of each cell.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from itertools import combinations

from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def structure(d: int, m: int):
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    r = d + 1
    block_of_edge = {}
    for k, cell in enumerate(cells):
        for a, b in combinations(cell, 2):
            block_of_edge[frozenset((a, b))] = k // r
    flux_edges = {frozenset((c[0], c[1])) for c in cells}
    adj = {i: set() for i in range(len(verts))}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj, block_of_edge, flux_edges


def closed_walks(adj, length):
    """All closed walks x0 x1 ... x_{length-1} x0 (as vertex tuples of length `length`)."""
    for start in adj:
        stack = [(start,)]
        while stack:
            walk = stack.pop()
            if len(walk) == length:
                if start in adj[walk[-1]]:
                    yield walk
                continue
            for y in adj[walk[-1]]:
                stack.append(walk + (y,))


def loops(walk):
    """Loop-erasure decomposition of the closed walk `walk` (x0 ... x_{n-1}, back to x0)."""
    sequence = list(walk[1:]) + [walk[0]]
    path = [walk[0]]
    found = []
    for y in sequence:
        if y in path:
            i = path.index(y)
            found.append(tuple(path[i:]) + (y,))
            del path[i + 1 :]
        else:
            path.append(y)
    return found


def _edges_of(loop):
    return [frozenset((loop[i], loop[i + 1])) for i in range(len(loop) - 1)]


def check(d: int, m: int) -> dict:
    adj, block_of_edge, flux_edges = structure(d, m)
    stats = {"walks": 0, "cross_walks": 0, "figure_eights": 0, "hole_hexagons": 0}
    for walk in closed_walks(adj, 6):
        stats["walks"] += 1
        loop_list = loops(walk)
        blocks_of_walk = {block_of_edge[e] for lp in loop_list for e in _edges_of(lp)}
        if len(blocks_of_walk) < 2:
            continue
        stats["cross_walks"] += 1
        long_loops = [lp for lp in loop_list if len(lp) - 1 >= 3]
        for lp in long_loops:
            lp_blocks = {block_of_edge[e] for e in _edges_of(lp)}
            length = len(lp) - 1
            if length in (3, 4):
                assert len(lp_blocks) == 1, ("short loop leaves its block", walk)
            else:
                assert length == 6 and len(loop_list) == 1
                if len(lp_blocks) > 1:
                    counts = {b: 0 for b in lp_blocks}
                    flux_blocks = set()
                    for e in _edges_of(lp):
                        counts[block_of_edge[e]] += 1
                        if e in flux_edges:
                            flux_blocks.add(block_of_edge[e])
                    assert len(lp_blocks) == 3 and set(counts.values()) == {2}, walk
                    assert len(flux_blocks) <= 1, ("hexagon with designated edges in two blocks", walk)
        if len(long_loops) == 1 and len(long_loops[0]) - 1 == 6:
            stats["hole_hexagons"] += 1
        else:
            stats["figure_eights"] += 1
            # every loop of length >= 3 lies in a single block, so the walk splits at glued vertices
            assert all(
                len({block_of_edge[e] for e in _edges_of(lp)}) == 1 for lp in long_loops
            )
    return stats


def orientation_combinations(d: int, m: int) -> dict:
    """For every pair of triangles in different blocks that meet at a vertex v, the set of
    orientation pairs (direction of the first triangle, direction of the second) of the closed
    6-walks that start at v and run around the first triangle and then around the second."""
    adj, block_of_edge, _ = structure(d, m)
    combos: dict = {}
    for walk in closed_walks(adj, 6):
        loop_list = loops(walk)
        if len(loop_list) != 2 or any(len(lp) - 1 != 3 for lp in loop_list):
            continue
        l1, l2 = loop_list
        b1 = {block_of_edge[e] for e in _edges_of(l1)}
        b2 = {block_of_edge[e] for e in _edges_of(l2)}
        if len(b1) != 1 or len(b2) != 1 or b1 == b2:
            continue
        if walk[0] != l1[0] or l1[0] != l2[0]:
            continue  # keep the walks based at the shared vertex that run triangle, triangle
        sign = lambda lp: 1 if lp[1] < lp[2] else -1
        key = (frozenset(l1), frozenset(l2))
        combos.setdefault(key, set()).add((sign(l1), sign(l2)))
    return combos


if __name__ == "__main__":
    for d, m in ((2, 1), (2, 2), (2, 3), (3, 2)):
        print(f"d={d} m={m}: {check(d, m)}")
