"""Block-additive law for the H6 defect with arbitrary axes (model "one").

Setting as in ``sg_simplex_h4_general_axes``: cell k of ``SG_d(m)`` carries
U_k = cos(phi) I - i sin(phi) n_k . sigma on its edge (v_0, v_1); the control uses one
common axis (Z). With s = sin(phi), c = cos(phi),

    Delta_6 = sum over level-one blocks b of
              ( 2 a0_b s^2 + 4 a1_b c s^2 - 4 b3_b s^3 ),

where, for the cells n_0, ..., n_d of the block b (local indices),

    a0_b = sum_{i<j}  W0[type][(i, j)]   * (n_i . n_j - 1),
    a1_b = sum_{i<j}  W1[type][(i, j)]   * (n_i . n_j - 1),
    b3_b = sum_{i<j<k} W3[type][(i, j, k)] * det(n_i, n_j, n_k),

and the weights depend only on the *type* of the block:

    I   the whole graph (m = 1),
    E0  / E1   the extreme block whose local corner 0 / 1 is a corner of the graph
               (all digits of the block index equal to 0 / 1),
    L   last base-(d+1) digit of the block index at least 2,
    G   every other block (last digit 0 or 1, not extreme).

No term couples cells of different blocks. Tr(H^6) is a trigonometric polynomial of
degree at most 6 in phi, so equality at 13 distinct rational nodes at a fixed
(d, m) and fixed rational axes is an identity for all angles. The weight tables below
were measured with one block randomized and the others on the control axis; this
module checks the resulting law exactly against the full trace for non-orthogonal
rational axes. In every dimension d >= 2 the weights are given by the formulas in
``weights`` (checked against measured tables for d = 2, ..., 5).

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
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
from computational.multiedge_p6_exact_certificate import NODES
from computational.sg_simplex_h4_general_axes import (
    CONTROL_AXIS,
    _rotation,
    axis_of_cell,
)
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

F = Fraction



_GLUED = {  # type -> (corner 0 glued, corner 1 glued, extra last-digit term)
    "I": (0, 0, 0),
    "E0": (0, 1, 0),
    "E1": (1, 0, 0),
    "G": (1, 1, 0),
    "L": (1, 1, 1),
}


@lru_cache(maxsize=None)
def weights(d: int, typ: str):
    """(W0, W1, W3) of a block of the given type in dimension d >= 2.

    W0, W1 map the local pair (i, j) to its weight, W3 maps (0, 1, j) to its weight.
    The weights of the whole graph (type I) are quadratic in d; each glued corner among the
    corners 0 and 1 adds a correction, and a block whose last digit is at least 2 (type L)
    has W0[(0, 1)] lowered by 12.
    """
    c0, c1, last = _GLUED[typ]
    k = c0 + c1
    w01 = -12 * (2 * d - 3) * (d - 1)
    w_s = 192 * d * d + 384 * d + 60
    w_r = 276 * d * d + 168 * d - 408
    f01 = 12 * (3 * d + 2) * (d - 1)
    f_s = -12 * (3 * d + 2)
    f_r = 24
    u = 36 * d + 24
    delta_s = 12 * d * (7 * d + 5)
    delta_r = -12 * d
    alpha, beta, gamma = 6 * d * (d - 1), -6 * d, 6 * d
    r = d + 1
    w0, w1, w3 = {}, {}, {}
    for i, j in combinations(range(r), 2):
        if (i, j) == (0, 1):
            w0[(i, j)] = w01 - 12 * last
            w1[(i, j)] = f01 + alpha * k
        elif i == 0:
            w0[(i, j)] = w_s + delta_s * c0
            w1[(i, j)] = f_s + beta * k
        elif i == 1:
            w0[(i, j)] = w_s + delta_s * c1
            w1[(i, j)] = f_s + beta * k
        else:
            w0[(i, j)] = w_r + delta_r * k
            w1[(i, j)] = f_r
    for j in range(2, r):
        w3[(0, 1, j)] = u + gamma * k
    return w0, w1, w3


def block_type(d: int, m: int, b: int) -> str:
    """Type of level-one block b (0 <= b < (d+1)**(m-1))."""
    if m == 1:
        return "I"
    r = d + 1
    digits = []
    x = b
    for _ in range(m - 1):
        digits.append(x % r)
        x //= r
    digits.reverse()  # most significant first; last digit = digits[-1]
    if len(set(digits)) == 1 and digits[0] in (0, 1):
        return f"E{digits[0]}"
    return "L" if digits[-1] >= 2 else "G"


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def _det3(u, v, w):
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        - u[1] * (v[0] * w[2] - v[2] * w[0])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def closed_form(d: int, m: int, t: Fraction, axes_of_cell) -> Fraction:
    c, s = _node(t)
    r = d + 1
    total = F(0)
    for b in range(r ** (m - 1)):
        w0, w1, w3 = weights(d, block_type(d, m, b))
        loc = [axes_of_cell(r * b + i) for i in range(r)]
        a0 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w0.items())
        a1 = sum(w * (_dot(loc[i], loc[j]) - 1) for (i, j), w in w1.items())
        b3 = sum(w * _det3(loc[i], loc[j], loc[k]) for (i, j, k), w in w3.items())
        total += 2 * a0 * s * s + 4 * a1 * c * s * s - 4 * b3 * s**3
    return total


def trace_h6(d: int, m: int, t: Fraction, axes_of_cell, control: bool) -> Fraction:
    """Exact Tr(H^6) = sum over blocks of |(H^3)[x][y]|_F^2."""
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


def node_values():
    return [F(a, b) for a, b in NODES]


def certify(d: int, m: int, axes_of_cell=axis_of_cell) -> int:
    for t in node_values():
        direct = trace_h6(d, m, t, axes_of_cell, False) - trace_h6(d, m, t, axes_of_cell, True)
        assert direct == closed_form(d, m, t, axes_of_cell), (d, m, t)
    return len(NODES)


if __name__ == "__main__":
    for d, levels in ((2, (1, 2, 3)), (3, (1, 2))):
        for m in levels:
            print(f"d={d} m={m}: exact identity at {certify(d, m)} nodes")
