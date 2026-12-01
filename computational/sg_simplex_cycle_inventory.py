"""Inventory of the closed walks of length 3 and 4 (simple cycles) on SG_d(m).

A cycle is *inside* when all its vertices lie in one elementary simplex (cell) and
*crossing* otherwise. With n = d + 1 the counts below are checked against exact
enumeration (see tests/test_sg_simplex_cycle_inventory.py):

    inside triangles   = n**m * C(n, 3)
    inside 4-cycles    = n**m * 3 * C(n, 4)
    crossing triangles = n**(m-1) * C(n, 3)
    crossing 4-cycles  = n**(m-1) * n (n-1) (n-2) (5n - 11) / 8

In every computed case the crossing cycles of length at most 4 are exactly those
lying in the level-one blocks (n cells glued at their corners); there are n**(m-1)
such blocks.

Uses only the standard library plus ``graph.sg_simplex_graph``.
"""

from __future__ import annotations

from itertools import combinations
from math import comb

from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def _adjacency(edges, n):
    adj = {i: set() for i in range(n)}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def triangles(edges, n) -> set[frozenset]:
    adj = _adjacency(edges, n)
    out = set()
    for a in range(n):
        for b in adj[a]:
            if b > a:
                for c in adj[a] & adj[b]:
                    if c > b:
                        out.add(frozenset((a, b, c)))
    return out


def four_cycles(edges, n) -> set[frozenset]:
    """Simple 4-cycles, each stored as its set of four edges."""
    adj = _adjacency(edges, n)
    out = set()
    for a in range(n):
        for c in range(a + 1, n):
            for b, d in combinations(sorted(adj[a] & adj[c]), 2):
                out.add(
                    frozenset(
                        frozenset(e) for e in ((a, b), (b, c), (c, d), (d, a))
                    )
                )
    return out


def inventory(d: int, m: int) -> dict[str, int]:
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    n = len(verts)
    cell_sets = [set(c) for c in cells]

    def inside(vertex_set):
        return any(vertex_set <= c for c in cell_sets)

    tri = triangles(edges, n)
    quad = four_cycles(edges, n)
    quad_inside = sum(1 for q in quad if inside(set().union(*q)))
    tri_inside = sum(1 for t in tri if inside(set(t)))
    return {
        "triangles_inside": tri_inside,
        "triangles_crossing": len(tri) - tri_inside,
        "four_cycles_inside": quad_inside,
        "four_cycles_crossing": len(quad) - quad_inside,
    }


def formulas(d: int, m: int) -> dict[str, int]:
    n = d + 1
    cross4_per_block = n * (n - 1) * (n - 2) * (5 * n - 11) // 8
    return {
        "triangles_inside": n**m * comb(n, 3),
        "triangles_crossing": n ** (m - 1) * comb(n, 3),
        "four_cycles_inside": n**m * 3 * comb(n, 4),
        "four_cycles_crossing": n ** (m - 1) * cross4_per_block,
    }


if __name__ == "__main__":
    for d, m in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)):
        got, want = inventory(d, m), formulas(d, m)
        print(f"d={d} m={m}: {got}  matches formulas: {got == want}")
