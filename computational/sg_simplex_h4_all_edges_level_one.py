"""Model "all", H4 defect, arbitrary axes, level one (d = 2, 3), certified exactly.

Setting: every edge (v_i, v_j), i < j, of cell k of ``SG_d(1)`` carries the rotation
U_k = cos(phi) I - i sin(phi) n_k . sigma (direction v_i -> v_j, adjoint in the other
direction); the control uses one common axis (Z). With phi = theta / 2,

    Delta_4 = sum_{k=0..4} a_k cos(k phi) + sum_{k=1..4} b_k sin(k phi),

    a_k = const_k + sum_{i<j} P_k[i, j] g_ij + sum Q_k * (g_ab g_cd + ...),
    b_k = sum_{i<j<l} S_k[i, j, l] det(n_i, n_j, n_l),

with g_ij = n_i . n_j. For d = 2 only the constants, the g_ij and the determinant occur;
for d = 3 the three products g_01 g_23, g_02 g_13, g_03 g_12 occur with one common
coefficient Q_k. All coefficients are integers (``TABLES``); each a_k vanishes when all
axes equal the control axis, so the identity holds at g_ij = 1, det = 0.

Tr(H^4) is a trigonometric polynomial of degree at most 4 in phi, determined by nine
distinct angles; equality at nine rational nodes is an identity for all angles at the
checked (d, axes).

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
from computational.sg_simplex_h4_exact_certificate import _chebyshev
from computational.sg_simplex_h4_general_axes import (
    CONTROL_AXIS,
    NODE_VALUES,
    _rotation,
    axis_of_cell,
)
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

F = Fraction

# d -> {"cos": [(const, P-list, Q)], "sin": [(S-list)]} for k = 0..4 (cos) and k = 1..4 (sin).
# P-lists follow combinations(range(d+1), 2); S-lists follow combinations(range(d+1), 3).
TABLES = {
    2: {
        "cos": [
            (-28, (12, 4, 12), 0),
            (48, (-48, 48, -48), 0),
            (24, (-8, -8, -8), 0),
            (-48, (48, -48, 48), 0),
            (4, (-4, 4, -4), 0),
        ],
        "sin": [(144,), (-8,), (-48,), (4,)],
    },
    3: {
        "cos": [
            (-190, (54, 10, 6, 38, 10, 54), 6),
            (288, (-144, 0, 144, -144, 0, -144), 0),
            (152, (-32, 0, -32, -32, 0, -32), -8),
            (-288, (144, 0, -144, 144, 0, 144), 0),
            (38, (-22, -10, 26, -6, -10, -22), 2),
        ],
        "sin": [(216,) * 4, (-12, -28, -28, -12), (-72,) * 4, (6, 14, 14, 6)],
    },
}


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def _det3(u, v, w):
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def closed_form(d: int, t: Fraction, axes_of_cell) -> Fraction:
    c, s = _node(t)
    r = d + 1
    axes = [axes_of_cell(k) for k in range(r)]
    pairs = list(combinations(range(r), 2))
    triples = list(combinations(range(r), 3))
    g = {p: _dot(axes[p[0]], axes[p[1]]) for p in pairs}
    q = F(0)
    if d == 3:
        q = g[(0, 1)] * g[(2, 3)] + g[(0, 2)] * g[(1, 3)] + g[(0, 3)] * g[(1, 2)]
    tab = TABLES[d]
    total = F(0)
    for k, (const, plist, qk) in enumerate(tab["cos"]):
        a_k = const + sum(w * g[p] for w, p in zip(plist, pairs)) + qk * q
        ck, _ = _chebyshev(c, s, k)
        total += a_k * ck
    for k, slist in enumerate(tab["sin"], start=1):
        b_k = sum(w * _det3(*(axes[i] for i in tr)) for w, tr in zip(slist, triples))
        _, sk = _chebyshev(c, s, k)
        total += b_k * sk
    return total


def trace_h4(d: int, t: Fraction, axes_of_cell, control: bool) -> Fraction:
    """Exact Tr(H^4) for model "all" on SG_d(1)."""
    c, s = _node(t)
    verts, edges, cells = sg_simplex_graph_with_cells(d, 1)
    n = len(verts)
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    flux = {}
    for k, cell in enumerate(cells):
        u = _rotation(CONTROL_AXIS if control else axes_of_cell(k), c, s)
        for i, j in combinations(range(d + 1), 2):
            flux[(cell[i], cell[j])] = u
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


def certify(d: int, axes_of_cell=axis_of_cell) -> int:
    for t in NODE_VALUES:
        direct = trace_h4(d, t, axes_of_cell, False) - trace_h4(d, t, axes_of_cell, True)
        assert direct == closed_form(d, t, axes_of_cell), (d, t)
    return len(NODE_VALUES)


if __name__ == "__main__":
    for d in (2, 3):
        print(f"d={d}, m=1: exact identity at {certify(d)} nodes")
