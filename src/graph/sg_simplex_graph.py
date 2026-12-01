"""
Sierpinski simplex graphs SG_d(m) in every dimension d >= 1.

The level-0 graph is the complete graph on the d + 1 vertices of a d-simplex.
Level m consists of d + 1 copies of level m - 1, each shrunk by the factor 1/2
towards one vertex of the simplex; two copies meet in exactly one corner point.
For d = 2 this is the "tree of triangles" graph of ``sg_graph.py``, with the same
vertex numbering, edge set and face order; for d = 3 it is the Sierpinski
tetrahedron graph.

Vertices are stored as integer barycentric numerators (n_0, ..., n_d) with
n_0 + ... + n_d = 2**m, so all coordinates are exact.

Closed-form counts (checked in tests/test_sg_simplex_graph.py):
    n_cells(d, m)    = (d + 1)**m
    n_edges(d, m)    = C(d + 1, 2) * (d + 1)**m
    n_vertices(d, m) = ((d + 1)**(m + 1) + d + 1) // 2
"""
from typing import List, Tuple

Point = Tuple[int, ...]


def sg_simplex_graph_with_cells(
    d: int, level: int
) -> Tuple[List[Point], List[Tuple[int, int]], List[Tuple[int, ...]]]:
    """
    Build the level-`level` Sierpinski simplex graph of dimension `d`.

    Returns
    -------
    V : list of barycentric numerators (tuples of d + 1 integers summing to
        2**level), in order of first appearance
    E : list of (i, j) undirected edges with i < j
    cells : list of (d + 1)-tuples of vertex indices, one per elementary simplex,
            in a fixed traversal order. Elementary simplices have pairwise
            disjoint edge sets.
    """
    if d < 1:
        raise ValueError("dimension d must be at least 1")
    if level < 0:
        raise ValueError("level must be non-negative")

    corners = [tuple(1 if k == i else 0 for k in range(d + 1)) for i in range(d + 1)]
    V: List[Point] = list(corners)
    E = {(i, j) for i in range(d + 1) for j in range(i + 1, d + 1)}
    cells = [tuple(range(d + 1))]

    for step in range(1, level + 1):
        half = 2 ** (step - 1)
        new_V: List[Point] = []
        index = {}
        maps = []
        for i in range(d + 1):
            m = {}
            for j, q in enumerate(V):
                p = tuple(q[k] + (half if k == i else 0) for k in range(d + 1))
                if p not in index:
                    index[p] = len(new_V)
                    new_V.append(p)
                m[j] = index[p]
            maps.append(m)
        new_E = set()
        new_cells = []
        for m in maps:
            for a, b in E:
                new_E.add(tuple(sorted((m[a], m[b]))))
            for cell in cells:
                new_cells.append(tuple(m[v] for v in cell))
        V, E, cells = new_V, new_E, new_cells

    return V, sorted(E), cells


def n_vertices(d: int, level: int) -> int:
    return ((d + 1) ** (level + 1) + d + 1) // 2


def n_edges(d: int, level: int) -> int:
    return (d + 1) * d // 2 * (d + 1) ** level


def n_cells(d: int, level: int) -> int:
    return (d + 1) ** level
