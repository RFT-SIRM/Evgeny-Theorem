"""H4 defect on SG_d(m) for arbitrary rational unit axes, certified exactly.

Model "one" of ``sg_simplex_h4_exact_certificate`` with the axis of cell k replaced by
an arbitrary unit vector n_k in R^3 (the control uses one common axis, here Z). The
rotation on the edge (v_0, v_1) of cell k is

    U_k = cos(phi) I - i sin(phi) n_k . sigma,   phi = theta / 2.

From the cycle expansion of ``sg_simplex_h4_cycle_expansion`` each 4-cycle with two
rotated edges in cells i, j contributes -16 s^2 (1 - n_i . n_j) with s = sin(phi), and
these cycles are the pairs of cells of a level-one block other than its first two
cells. Hence

    Delta_4 = -16 s^2 * sum over level-one blocks b
                         sum over pairs (i < j) of cells of b, (i, j) != (first, second)
                         of (1 - n_i . n_j).

For the axes X, Y, Z by k mod 3 this is -16 (N_diff - 1) (d+1)**(m-1) s^2.

Exactness: Tr(H^4) is a trigonometric polynomial of degree at most 4 in phi, so
equality at nine distinct rational nodes (cos phi, sin phi rational) proves the
identity for all real angles at the checked (d, m) and axes.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from fractions import Fraction

from computational.multiedge_p4_exact_certificate import (
    ONE,
    ZERO,
    _badd,
    _bdagger,
    _bmul,
    _bneg,
    _node,
)
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

F = Fraction
# Rational unit vectors (squared lengths equal 1).
AXIS_POOL = [
    (F(1), F(0), F(0)),
    (F(0), F(1), F(0)),
    (F(0), F(0), F(1)),
    (F(3, 5), F(4, 5), F(0)),
    (F(0), F(5, 13), F(12, 13)),
    (F(8, 17), F(0), F(15, 17)),
    (F(2, 3), F(1, 3), F(2, 3)),
    (F(1, 3), F(2, 3), F(2, 3)),
    (F(-6, 7), F(2, 7), F(3, 7)),
    (F(4, 9), F(4, 9), F(7, 9)),
]
CONTROL_AXIS = (F(0), F(0), F(1))
NODE_VALUES = (F(0), F(1), F(-1), F(2), F(-2), F(1, 2), F(-1, 2), F(3), F(-3))


def axis_of_cell(k: int):
    return AXIS_POOL[(7 * k + 3) % len(AXIS_POOL)]


def _rotation(axis, c: Fraction, s: Fraction):
    """cos(phi) I - i sin(phi) n.sigma as four Gaussian rationals (row-major)."""
    x, y, z = axis
    return (
        (c, -s * z),
        (-s * y, -s * x),
        (s * y, -s * x),
        (c, s * z),
    )


def trace_h4(d: int, m: int, t: Fraction, axes_of_cell, control: bool) -> Fraction:
    """Exact Tr(H^4) at cos(phi), sin(phi) = _node(t)."""
    c, s = _node(t)
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    n = len(verts)
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    flux = {}
    for k, cell in enumerate(cells):
        axis = CONTROL_AXIS if control else axes_of_cell(k)
        flux[(cell[0], cell[1])] = _rotation(axis, c, s)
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
    nb = {x: [x] for x in range(n)}
    for (x, y) in blocks:
        if x != y:
            nb[x].append(y)
    total = F(0)
    for x in range(n):
        acc = {}
        for z in nb[x]:
            hxz = blocks[(x, z)]
            for y in nb[z]:
                term = _bmul(hxz, blocks[(z, y)])
                acc[y] = _badd(acc[y], term) if y in acc else term
        for blk in acc.values():
            for e in blk:
                total += e[0] * e[0] + e[1] * e[1]
    return total


def _dot(u, v) -> Fraction:
    return sum(a * b for a, b in zip(u, v))


def closed_form(d: int, m: int, t: Fraction, axes_of_cell) -> Fraction:
    _, s = _node(t)
    size = d + 1
    total = F(0)
    for block in range(size ** (m - 1)):
        base = size * block
        for i in range(size):
            for j in range(i + 1, size):
                if (i, j) == (0, 1):
                    continue
                total += 1 - _dot(axes_of_cell(base + i), axes_of_cell(base + j))
    return -16 * s * s * total


def certify(d: int, m: int, axes_of_cell=axis_of_cell) -> int:
    for t in NODE_VALUES:
        direct = trace_h4(d, m, t, axes_of_cell, False) - trace_h4(d, m, t, axes_of_cell, True)
        assert direct == closed_form(d, m, t, axes_of_cell), (d, m, t)
    return len(NODE_VALUES)


if __name__ == "__main__":
    for d, levels in ((2, (1, 2, 3)), (3, (1, 2, 3)), (4, (1, 2)), (5, (1,))):
        for m in levels:
            print(f"d={d} m={m}: exact identity at {certify(d, m)} nodes")
