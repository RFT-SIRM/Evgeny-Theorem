"""Exact certificate for the sixth-moment defect on Sierpinski simplex graphs.

Model "one" of ``sg_simplex_h4_exact_certificate``: only the edge (v_0, v_1) of cell k
carries the rotation exp(-i (theta/2) sigma_axis) about X, Y, Z according to k mod 3, the
control uses Z on every cell, and

    Delta_6 = Tr(H^6) - Tr(H_control^6),   H = D - A.

Closed form (phi = theta / 2, s = sin phi, c = cos phi, r = d + 1)
------------------------------------------------------------------
    Delta_6 = 2 a0 s^2 + 4 a1 c s^2 - 4 b3 s^3,

with, for m >= 2 and x in {a0, a1, b3},  x(m) = A_x * r**(m-2) + B_x  (``TABLES``), and
for m = 1 the same a1, b3 and the value ``A0_LEVEL_ONE`` of a0. The three terms are the
cos 0 / cos 2phi, cos phi / cos 3phi and sin phi / sin 3phi Fourier modes of the defect
(the other harmonics up to degree 6 vanish).

For d = 2 this is the geometric-orientation closed form of
``docs/MULTIEDGE_COMPARISON.md`` (A6, B6).

Why 13 nodes prove the identity at a fixed (d, m)
-------------------------------------------------
Tr(H^6) is a trigonometric polynomial of degree at most 6 in phi, determined by its values
at 13 distinct angles. The nodes are phi = 2 arctan(a / b) for 13 distinct rationals, with
cos phi = (b^2 - a^2) / (a^2 + b^2) and sin phi = 2ab / (a^2 + b^2). The operator is
scaled by the integer D = a^2 + b^2, so Tr(H^6) = Tr((D H)^6) / D^6 is computed in Python
integers. The statement for all m is the recurrence Delta_6(m + 1) = (d + 1) Delta_6(m)
+ const for m >= 2; it is checked here only for the levels that are run.

Uses only the standard library plus the repository's graph modules.
"""

from __future__ import annotations

from fractions import Fraction

from computational.multiedge_p6_exact_certificate import (
    NODES,
    _badd,
    _bdagger,
    _bmul,
    _bneg,
    _scaled_rotation,
    _times_h,
)
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

# d -> {x: (A_x, B_x)} with x(m) = A_x * (d+1)**(m-2) + B_x for m >= 2.
TABLES: dict[int, dict[str, tuple[int, int]]] = {
    2: {"a0": (-12264, 912), "a1": (360, -24), "b3": (360, -24)},
    3: {"a0": (-56232, 2736), "a1": (576, -36), "b3": (672, -36)},
    4: {"a0": (-192864, 6048), "a1": (720, -48), "b3": (1080, -48)},
    5: {"a0": (-544776, 13800), "a1": (2448, -120), "b3": (3168, -120)},
    6: {"a0": (-1198452, 22536), "a1": (3024, -144), "b3": (4368, -144)},
}
# a0 at level one (differs from the m >= 2 law).
A0_LEVEL_ONE: dict[int, int] = {2: -3180, 3: -11328, 4: -32532, 5: -77004, 6: -148680}


def coefficients(d: int, m: int) -> tuple[Fraction, Fraction, Fraction]:
    """(a0, a1, b3) at level m (m >= 1)."""
    r = d + 1
    t = TABLES[d]
    level = Fraction(r) ** (m - 2)

    def law(name):
        a, b = t[name]
        return a * level + b

    a0 = Fraction(A0_LEVEL_ONE[d]) if m == 1 else law("a0")
    return a0, law("a1"), law("b3")


def closed_form(d: int, m: int, node: tuple[int, int]) -> Fraction:
    na, nb = node
    den = na * na + nb * nb
    c, s = Fraction(nb * nb - na * na, den), Fraction(2 * na * nb, den)
    a0, a1, b3 = coefficients(d, m)
    return 2 * a0 * s * s + 4 * a1 * c * s * s - 4 * b3 * s**3


def trace_h6(d: int, m: int, node: tuple[int, int], control: bool) -> Fraction:
    """Exact Tr(H^6) = sum over blocks of |(H^3)[x][y]|_F^2 (H Hermitian)."""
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
        flux[(cell[0], cell[1])] = _scaled_rotation(axis, cd, sd, 1)
    identity = (den, 0, 0, 0, 0, 0, den, 0)
    blocks = {}
    for x in range(n):
        dx = degree[x] * den
        blocks[(x, x)] = (dx, 0, 0, 0, 0, 0, dx, 0)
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
    rows = [{y: blocks[(x, y)] for y in nb_lists[x]} for x in range(n)]
    for _ in range(2):
        rows = _times_h(n, rows, blocks, nb_lists)
    total = 0
    for row in rows:
        for blk in row.values():
            total += sum(e * e for e in blk)
    return Fraction(total, den**6)


def exact_defect(d: int, m: int, node: tuple[int, int]) -> Fraction:
    return trace_h6(d, m, node, False) - trace_h6(d, m, node, True)


def certify(d: int, m: int) -> int:
    """Check Delta_6 exactly at 13 nodes (identity for all angles at (d, m))."""
    for node in NODES:
        assert exact_defect(d, m, node) == closed_form(d, m, node), (d, m, node)
    return len(NODES)


if __name__ == "__main__":
    for d, levels in ((2, (1, 2, 3, 4)), (3, (1, 2, 3)), (4, (1, 2))):
        for m in levels:
            print(f"d={d} m={m}: exact identity at {certify(d, m)} nodes")
