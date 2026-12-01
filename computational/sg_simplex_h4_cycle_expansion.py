"""Cycle expansion of the fourth-moment defect for the one-flux-edge model.

Setting as in ``sg_simplex_h4_exact_certificate`` (model "one"): the edge
(v_0, v_1) of cell k carries a rotation about the axis X, Y, Z chosen by k mod 3,
the control uses Z everywhere.

Expansion
---------
With H = D - A, D diagonal, A[x, y] = U(x -> y):

    Tr(H^4) = Tr D^4 + 4 Tr(D^2 A^2) + 2 Tr(D A D A) - 4 Tr(D A^3) + Tr A^4,

(the terms Tr(D^3 A) vanish). Tr(D^2 A^2) and Tr(D A D A) do not depend on the
rotations. A closed walk of length 3 is a triangle and a closed walk of length 4 is
either backtracking (trivial holonomy) or a simple 4-cycle, so

    Delta_4 = -8 * sum over triangles (d_a + d_b + d_c) * dRe Tr W_triangle
              + 8 * sum over simple 4-cycles dRe Tr W_cycle,

where dRe Tr W is the value for H minus the value for the control.

Classification (checked by ``check_classification``)
----------------------------------------------------
* every triangle carries at most one rotated edge, so dRe Tr W = 0;
* every simple 4-cycle carries 0, 1 or exactly 2 rotated edges; with exactly two they
  belong to different cells and are traversed in opposite directions;
* for two rotated edges in cells i, j with unit axes n_i, n_j and opposite directions
  Tr W = 2 (cos^2(phi) + sin^2(phi) n_i . n_j), the control gives 2, hence
  dRe Tr W = -2 sin^2(phi) (1 - n_i . n_j), which is -2 s^2 for different axes and
  0 for equal axes;
* the cycles with two rotated edges correspond one to one to the pairs of cells in a
  level-one block except the pair of its first two cells (copies 0 and 1).

Consequently Delta_4 = -16 s^2 * n^(m-1) * (N_diff - 1) with n = d + 1.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

import cmath
import math
from collections import Counter
from itertools import combinations

from computational.sg_simplex_cycle_inventory import four_cycles, triangles
from computational.sg_simplex_h4_exact_certificate import n_diff
from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def order_cycle(edge_set) -> list[int]:
    adj: dict[int, list[int]] = {}
    for e in edge_set:
        u, v = tuple(e)
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    start = min(adj)
    order, prev, cur = [start], None, start
    while True:
        nxt = adj[cur][0] if prev is None else [x for x in adj[cur] if x != prev][0]
        if nxt == start:
            return order
        order.append(nxt)
        prev, cur = cur, nxt


def _setup(d: int, m: int):
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    n = len(verts)
    flux = {(c[0], c[1]): k for k, c in enumerate(cells)}
    return n, edges, cells, flux


def _flux_edges_of_cycle(order, flux):
    out = []
    for i in range(len(order)):
        u, v = order[i], order[(i + 1) % len(order)]
        if (u, v) in flux:
            out.append((flux[(u, v)], +1))
        elif (v, u) in flux:
            out.append((flux[(v, u)], -1))
    return out


def check_classification(d: int, m: int) -> dict:
    """Verify the classification above for SG_d(m); returns summary counts."""
    n, edges, cells, flux = _setup(d, m)
    stats: Counter = Counter()
    for t in triangles(edges, n):
        a, b, c = sorted(t)
        k = len(_flux_edges_of_cycle([a, b, c], flux))
        assert k <= 1, ("triangle with two rotated edges", t)
        stats[("triangle", k)] += 1
    pairs = []
    for q in four_cycles(edges, n):
        fl = _flux_edges_of_cycle(order_cycle(q), flux)
        assert len(fl) <= 2, ("4-cycle with more than two rotated edges", q)
        if len(fl) == 2:
            (c1, s1), (c2, s2) = fl
            assert c1 != c2 and s1 * s2 == -1, ("unexpected pair", q, fl)
            pairs.append((min(c1, c2), max(c1, c2)))
        stats[("4-cycle", len(fl))] += 1
    size = d + 1
    expected = []
    for block in range(size ** (m - 1)):
        base = size * block
        expected += [
            (base + i, base + j)
            for i, j in combinations(range(size), 2)
            if (i, j) != (0, 1)
        ]
    assert sorted(pairs) == sorted(expected), "pair correspondence fails"
    stats["two_flux_pairs"] = len(pairs)
    return dict(stats)


def _rotation(axis: int, phi: float):
    c, s = math.cos(phi), math.sin(phi)
    if axis == 0:
        return ((c, -1j * s), (-1j * s, c))
    if axis == 1:
        return ((c, -s), (s, c))
    return ((c - 1j * s, 0), (0, c + 1j * s))


def _mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2)
    )


def _dag(a):
    return ((a[0][0].conjugate(), a[1][0].conjugate()), (a[0][1].conjugate(), a[1][1].conjugate()))


def _re_trace(order, flux_axis, phi):
    w = ((1, 0), (0, 1))
    for i in range(len(order)):
        u, v = order[i], order[(i + 1) % len(order)]
        if (u, v) in flux_axis:
            w = _mul(w, _rotation(flux_axis[(u, v)], phi))
        elif (v, u) in flux_axis:
            w = _mul(w, _dag(_rotation(flux_axis[(v, u)], phi)))
    return (w[0][0] + w[1][1]).real


def expansion_defect(d: int, m: int, theta: float) -> float:
    """Delta_4 computed from the triangle and 4-cycle sums (floating point)."""
    n, edges, cells, flux = _setup(d, m)
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    phi = theta / 2
    axis = {e: k % 3 for e, k in flux.items()}
    control = {e: 2 for e in flux}
    total = 0.0
    for t in triangles(edges, n):
        order = sorted(t)
        delta = _re_trace(order, axis, phi) - _re_trace(order, control, phi)
        total += -8 * sum(degree[v] for v in order) * delta
    for q in four_cycles(edges, n):
        order = order_cycle(q)
        total += 8 * (_re_trace(order, axis, phi) - _re_trace(order, control, phi))
    return total


def closed_form(d: int, m: int, theta: float) -> float:
    return -16 * (n_diff(d) - 1) * (d + 1) ** (m - 1) * math.sin(theta / 2) ** 2


if __name__ == "__main__":
    for d, m in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1)):
        print(f"d={d} m={m}: {check_classification(d, m)}")
        print("   expansion:", expansion_defect(d, m, 1.3), "closed form:", closed_form(d, m, 1.3))
