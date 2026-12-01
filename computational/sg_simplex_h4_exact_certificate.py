"""Exact certificates for the fourth-moment defect on Sierpinski simplex graphs.

Graph: ``SG_d(m)`` from ``graph.sg_simplex_graph`` (d = 2 is the triangle graph,
d = 3 the Sierpinski tetrahedron graph). The elementary cells k = 0, 1, ... are
taken in the order returned by ``sg_simplex_graph_with_cells`` and every cell
(v_0, ..., v_d) carries SU(2) rotations about the axis X, Y, Z chosen by k mod 3.
A rotation on the directed edge v_i -> v_j (i < j) is
exp(-i (theta/2) sigma_axis); the reverse direction carries the adjoint. The
operator is H = D - A with D the degree and A[x, y] = U(x -> y). The control
uses the Z axis on every cell, and the defect is

    Delta_4 = Tr(H^4) - Tr(H_control^4).

Two models, kept separate
-------------------------
"one": only the edge (v_0, v_1) of each cell carries a rotation (all other
       edges carry the identity), i.e. the geometric-orientation one-flux-edge
       model of ``docs/ORIENTATION_NOTE.md``.
"all": all d(d+1)/2 edges (v_i, v_j), i < j, of each cell carry the same
       rotation angle theta.

Closed forms certified (phi = theta / 2, s = sin phi)
-----------------------------------------------------
"one":  Delta_4 = -16 (N_diff(d) - 1) (d + 1)**(m - 1) s**2,
        N_diff(d) = C(d+1, 2) - sum_a C(n_a, 2), n_a = #{k <= d : k mod 3 = a},
        the number of pairs of level-one copies whose axes differ.
"all":  Delta_4 = (d + 1)**(m - 1) * (a_0 + sum_{k=1..4} a_k cos(k phi) + b_k sin(k phi))
        with the integer tables ``ALL_TABLES`` (d = 2, 3, 4).

Why nine nodes prove the identity at a fixed level
--------------------------------------------------
Tr(H^4) is a sum of products of at most four entries, each linear in
(cos phi, sin phi), so for fixed (d, m) it is a trigonometric polynomial of degree
at most 4 in phi, determined by its values at nine distinct angles. The nodes are
phi = 2 arctan(t) for nine distinct rationals t = a / b, with
cos phi = (b^2 - a^2) / (a^2 + b^2) and sin phi = 2ab / (a^2 + b^2) exactly. The
operator is multiplied by the integer D = a^2 + b^2 so all arithmetic is done in
Python integers and Tr(H^4) = Tr((D H)^4) / D^4. Equality at the nine nodes gives
the identity for all real angles at that (d, m). The statement for all m is the
recurrence Delta_4(m + 1) = (d + 1) Delta_4(m); it is checked here only for the
levels that are run.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from math import comb

from computational.multiedge_p6_exact_certificate import (
    _badd,
    _bdagger,
    _bmul,
    _bneg,
    _scaled_rotation,
)
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

NODES = ((0, 1), (1, 1), (-1, 1), (2, 1), (-2, 1), (1, 2), (-1, 2), (3, 1), (-3, 1))

# (a_0..a_4, b_0..b_4) for the "all" model at level m = 1; level m scales by (d+1)**(m-1).
ALL_TABLES: dict[int, tuple[tuple[int, ...], tuple[int, ...]]] = {
    2: ((-28, 48, 24, -48, 4), (0, 144, -8, -48, 4)),
    3: ((-184, 432, 120, -432, 64), (0, 432, -24, -144, 12)),
    4: ((-652, 1152, 496, -1152, 156), (0, 576, 0, -192, 0)),
}


def n_diff(d: int) -> int:
    counts = [sum(1 for k in range(d + 1) if k % 3 == a) for a in range(3)]
    return comb(d + 1, 2) - sum(comb(c, 2) for c in counts)


def _cs(node: tuple[int, int]) -> tuple[Fraction, Fraction]:
    a, b = node
    den = a * a + b * b
    return Fraction(b * b - a * a, den), Fraction(2 * a * b, den)


def trace_h4(d: int, m: int, node: tuple[int, int], model: str, control: bool) -> Fraction:
    """Exact Tr(H^4) = sum over blocks of |(H^2)[x][y]|_F^2 (H Hermitian)."""
    if model not in ("one", "all"):
        raise ValueError(model)
    na, nb = node
    den = na * na + nb * nb
    cd, sd = nb * nb - na * na, 2 * na * nb
    verts, edges, cells = sg_simplex_graph_with_cells(d, m)
    n = len(verts)
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    flux = {}
    for k, cell in enumerate(cells):
        axis = 2 if control else k % 3
        sides = [(cell[0], cell[1])] if model == "one" else [
            (cell[i], cell[j]) for i, j in combinations(range(d + 1), 2)
        ]
        for side in sides:
            flux[side] = _scaled_rotation(axis, cd, sd, 1)
    identity = (den, 0, 0, 0, 0, 0, den, 0)
    blocks = {}
    for x in range(n):
        blocks[(x, x)] = tuple(degree[x] * e for e in (den, 0, 0, 0, 0, 0, den, 0))
    for a, b in edges:
        if (a, b) in flux:
            u = flux[(a, b)]
        elif (b, a) in flux:
            u = _bdagger(flux[(b, a)])
        else:
            u = identity
        blocks[(a, b)] = _bneg(u)
        blocks[(b, a)] = _bneg(_bdagger(u))
    nb_lists = {x: [x] for x in range(n)}
    for (x, y) in blocks:
        if x != y:
            nb_lists[x].append(y)
    total = 0
    for x in range(n):
        acc = {}
        for z in nb_lists[x]:
            hxz = blocks[(x, z)]
            for y in nb_lists[z]:
                term = _bmul(hxz, blocks[(z, y)])
                acc[y] = _badd(acc[y], term) if y in acc else term
        for blk in acc.values():
            total += sum(e * e for e in blk)
    return Fraction(total, den**4)


def _chebyshev(c: Fraction, s: Fraction, k: int) -> tuple[Fraction, Fraction]:
    """(cos k phi, sin k phi) from (cos phi, sin phi), exactly."""
    re, im = Fraction(1), Fraction(0)
    for _ in range(k):
        re, im = re * c - im * s, re * s + im * c
    return re, im


def closed_form(d: int, m: int, model: str, node: tuple[int, int]) -> Fraction:
    c, s = _cs(node)
    if model == "one":
        return -16 * (n_diff(d) - 1) * (d + 1) ** (m - 1) * s * s
    a, b = ALL_TABLES[d]
    total = Fraction(a[0])
    for k in range(1, 5):
        ck, sk = _chebyshev(c, s, k)
        total += a[k] * ck + b[k] * sk
    return (d + 1) ** (m - 1) * total


def exact_defect(d: int, m: int, model: str, node: tuple[int, int]) -> Fraction:
    return trace_h4(d, m, node, model, False) - trace_h4(d, m, node, model, True)


def certify(d: int, m: int, model: str) -> int:
    """Check Delta_4 exactly at the nine nodes (identity for all angles at (d, m))."""
    for node in NODES:
        assert exact_defect(d, m, model, node) == closed_form(d, m, model, node), (d, m, model, node)
    return len(NODES)


if __name__ == "__main__":
    import sys

    jobs = [("one", 2, (1, 2, 3, 4)), ("one", 3, (1, 2, 3)), ("one", 4, (1, 2)),
            ("all", 2, (1, 2, 3)), ("all", 3, (1, 2)), ("all", 4, (1,))]
    if len(sys.argv) > 1:
        jobs = [(a.split(":")[0], int(a.split(":")[1]), (int(a.split(":")[2]),)) for a in sys.argv[1:]]
    for model, d, levels in jobs:
        for m in levels:
            count = certify(d, m, model)
            print(f"model={model} d={d} m={m}: exact identity verified at {count} nodes")
