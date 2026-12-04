"""A glued corner acts on a block as d extra neighbours of degree 2d.

Take the isolated block ``SG_d(1)`` (model "one": the edge (v_0, v_1) of cell k carries
U_k = cos(phi) I - i sin(phi) n_k . sigma, the control uses Z) and glue its corner 0 and/or
corner 1 by attaching d pendant vertices to the corner. A pendant vertex w is joined to the
corner by an edge with the identity connection and has D-degree 2d (the degree of a vertex of
the neighbouring block); the corner then has degree 2d as in the glued graph. Then, with the
weights of ``sg_simplex_h6_block_law.weights``,

    Delta_6 = 2 a0 s^2 + 4 a1 c s^2 - 4 b3 s^3     (one block, types I, E0, E1, G)

for the types

    I   no corner glued,
    E0  corner 1 glued (corner 0 is a corner of the graph),
    E1  corner 0 glued,
    G   both corners glued.

So the corrections of the block law for a glued corner are exactly the effect of the closed
neighbourhood of the corner in the neighbouring block: the degree of the corner in D and the
excursions v -> w -> v of length 2. (Type L has the additional 6-cycle of
``docs/SG3D_H6_TYPE_RULE.md`` and is not part of this model.) The identity is checked exactly
at 13 rational angle nodes for non-orthogonal rational axes.

The more general statement (``weights_pp``): for any numbers p0, p1 of pendant neighbours at the
corners 0 and 1, of any degree, the weights are explicit polynomials in d, p0, p1; the types I, E0,
E1, G are the values at p0, p1 in {0, d}.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations

from computational.multiedge_p4_exact_certificate import (
    ONE,
    ZERO,
    _badd,
    _bdagger,
    _bmul,
    _bneg,
    _node,
)
from computational.sg_simplex_h4_general_axes import CONTROL_AXIS, _rotation, axis_of_cell
from computational.sg_simplex_h6_block_law import NODES, _det3, _dot, weights
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

F = Fraction

GLUED = {"I": (), "E0": (1,), "E1": (0,), "G": (0, 1)}


def _corners(cells, r):
    sets = [set(c) for c in cells[:r]]
    (v0,) = sets[0] - set().union(*sets[1:])
    (v1,) = sets[1] - set().union(*(sets[i] for i in range(r) if i != 1))
    return v0, v1


def trace_h6(d: int, t: Fraction, axes_of_cell, control: bool, glued) -> Fraction:
    """Exact Tr(H^6) of the block with d pendant vertices at each glued corner."""
    counts = [d if i in glued else 0 for i in (0, 1)]
    return trace_h6_pp(d, t, axes_of_cell, control, counts[0], counts[1], 2 * d)


def trace_h6_pp(
    d: int, t: Fraction, axes_of_cell, control: bool, p0: int, p1: int, leaf_degree: int
) -> Fraction:
    """Exact Tr(H^6) of the block with p0, p1 pendant vertices at the corners 0, 1.

    Every pendant vertex is joined by an edge with the identity connection and has D-degree
    `leaf_degree`; the degree of the corner counts the pendant edges.
    """
    c, s = _node(t)
    verts, edges, cells = sg_simplex_graph_with_cells(d, 1)
    r = d + 1
    corner = _corners(cells, r)
    n = len(verts)
    degree = [F(0)] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    pendant = []
    for which, count in ((0, p0), (1, p1)):
        v = corner[which]
        for _ in range(count):
            pendant.append((v, n))
            degree[v] += 1
            degree.append(F(leaf_degree))
            n += 1
    flux = {}
    for k, cell in enumerate(cells):
        flux[(cell[0], cell[1])] = _rotation(CONTROL_AXIS if control else axes_of_cell(k), c, s)
    identity = (ONE, ZERO, ZERO, ONE)
    blocks = {}
    for x in range(n):
        dx = (F(degree[x]), F(0))
        blocks[(x, x)] = (dx, ZERO, ZERO, dx)
    for a, b in edges:
        if (a, b) in flux:
            u = flux[(a, b)]
        elif (b, a) in flux:
            u = _bdagger(flux[(b, a)])
        else:
            u = identity
        blocks[(a, b)] = _bneg(u)
        blocks[(b, a)] = _bneg(_bdagger(u))
    for v, w in pendant:
        blocks[(v, w)] = _bneg(identity)
        blocks[(w, v)] = _bneg(identity)
    nb = {x: [x] for x in range(n)}
    for (x, y) in blocks:
        if x != y:
            nb[x].append(y)

    def times_h(rows):
        out = []
        for x in range(n):
            acc = {}
            for z, hxz in rows[x].items():
                for y in nb[z]:
                    term = _bmul(hxz, blocks[(z, y)])
                    acc[y] = _badd(acc[y], term) if y in acc else term
            out.append(acc)
        return out

    rows = [{y: blocks[(x, y)] for y in nb[x]} for x in range(n)]
    rows = times_h(times_h(rows))
    total = F(0)
    for row in rows:
        for blk in row.values():
            for e in blk:
                total += e[0] * e[0] + e[1] * e[1]
    return total


def block_value(d: int, t: Fraction, axes_of_cell, typ: str) -> Fraction:
    """2 a0 s^2 + 4 a1 c s^2 - 4 b3 s^3 of one block from the block-law weights."""
    c, s = _node(t)
    r = d + 1
    loc = [axes_of_cell(i) for i in range(r)]
    w0, w1, w3 = weights(d, typ)
    a0 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w0.items())
    a1 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w1.items())
    b3 = sum(w * _det3(loc[i], loc[j], loc[k]) for (i, j, k), w in w3.items())
    return 2 * a0 * s * s + 4 * a1 * c * s * s - 4 * b3 * s**3


def weights_pp(d: int, p0: int, p1: int):
    """Weights of a block whose corners 0 and 1 have p0 and p1 outside neighbours.

    Polynomials in d, p0, p1; the degree of the neighbours does not matter. For (p0, p1)
    equal to (0, 0), (0, d), (d, 0), (d, d) these are the weights of the types I, E0, E1, G
    of ``sg_simplex_h6_block_law.weights``.
    """
    w01 = -12 * (2 * d - 3) * (d - 1)
    w_s = 192 * d * d + 384 * d + 60
    w_r = 276 * d * d + 168 * d - 408
    f01 = 12 * (3 * d + 2) * (d - 1)
    f_s = -12 * (3 * d + 2)
    u = 36 * d + 24

    def delta_s(p):
        return 12 * p * p + (72 * d + 60) * p

    total = p0 + p1
    r = d + 1
    w0, w1, w3 = {}, {}, {}
    for i, j in combinations(range(r), 2):
        if (i, j) == (0, 1):
            w0[(i, j)], w1[(i, j)] = w01, f01 + 6 * (d - 1) * total
        elif i == 0:
            w0[(i, j)], w1[(i, j)] = w_s + delta_s(p0), f_s - 6 * total
        elif i == 1:
            w0[(i, j)], w1[(i, j)] = w_s + delta_s(p1), f_s - 6 * total
        else:
            w0[(i, j)], w1[(i, j)] = w_r - 12 * total, 24
    for j in range(2, r):
        w3[(0, 1, j)] = u + 6 * total
    return w0, w1, w3


def block_value_pp(d: int, t: Fraction, axes_of_cell, p0: int, p1: int) -> Fraction:
    c, s = _node(t)
    loc = [axes_of_cell(i) for i in range(d + 1)]
    w0, w1, w3 = weights_pp(d, p0, p1)
    a0 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w0.items())
    a1 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w1.items())
    b3 = sum(w * _det3(loc[i], loc[j], loc[k]) for (i, j, k), w in w3.items())
    return 2 * a0 * s * s + 4 * a1 * c * s * s - 4 * b3 * s**3


def certify_pp(d: int, p0: int, p1: int, leaf_degree: int = 1, axes_of_cell=axis_of_cell) -> int:
    """Exact check at 13 nodes for p0, p1 pendant neighbours of any degree."""
    for node in NODES:
        t = F(*node)
        direct = trace_h6_pp(d, t, axes_of_cell, False, p0, p1, leaf_degree) - trace_h6_pp(
            d, t, axes_of_cell, True, p0, p1, leaf_degree
        )
        assert direct == block_value_pp(d, t, axes_of_cell, p0, p1), (d, p0, p1, node)
    return len(NODES)


def certify(d: int, typ: str, axes_of_cell=axis_of_cell) -> int:
    for node in NODES:
        t = F(*node)
        direct = trace_h6(d, t, axes_of_cell, False, GLUED[typ]) - trace_h6(
            d, t, axes_of_cell, True, GLUED[typ]
        )
        assert direct == block_value(d, t, axes_of_cell, typ), (d, typ, node)
    return len(NODES)


if __name__ == "__main__":
    for d in (2, 3, 4):
        for typ in ("I", "E0", "E1", "G"):
            print(f"d={d} type {typ}: exact identity at {certify(d, typ)} nodes")
