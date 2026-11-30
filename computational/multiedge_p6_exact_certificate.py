"""Exact certificate for the sixth-moment defect of the multiedge SU(2) operator.

Same model, axes and control as ``multiedge_p4_exact_certificate`` (see that
module for the definition): every directed side of every face carries a
rotation, the three sides of a face use the angles theta_1, theta_2, theta_3
about the axis X, Y, Z chosen by the face index modulo 3, and the control uses
the Z axis everywhere. The defect is

    Delta_6(m; theta) = Tr(H^6) - Tr(H_control^6).

Statement certified (levels m >= 2)
-----------------------------------
With phi_j = theta_j / 2 and z_j = exp(i phi_j),

    Delta_6(m; theta) = sum_k (A_k * 3**(m - 2) + B_k) * z_1^k1 z_2^k2 z_3^k3

over the 41 Fourier modes k of ``HALF_MODES`` together with their complex
conjugates (A_{-k} = conj(A_k), B_{-k} = conj(B_k)). Level m = 1 does not obey
this law (21 of the 41 modes differ) and is not claimed.

Why a finite grid is a proof for each fixed level m
---------------------------------------------------
Tr(H^6) is a sum of products of at most six matrix entries, each linear in
(cos phi_j, sin phi_j), so for fixed m it is a trigonometric polynomial of
degree at most 6 in each phi_j. It is determined by its values on a product
grid of 13 distinct nodes per variable. The nodes are phi = 2 arctan(t) for
thirteen distinct rationals t = a / b, with cos phi = (b^2 - a^2) / (a^2 + b^2)
and sin phi = 2ab / (a^2 + b^2) exactly. The operator is multiplied by the
integer L = D_1 D_2 D_3 (D_j = a_j^2 + b_j^2) so that all arithmetic is done in
Python integers, and Tr(H^6) = Tr((L H)^6) / L^6 exactly. The statement for all
m is the recurrence Delta_6(m + 1) = 3 Delta_6(m) + const for m >= 2; it is
checked here for the levels that are run (m = 2, 3, 4 on the full grid), not
proved for all m.

Uses only the standard library plus the repository's graph module.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

from graph.sg_graph import sg_tree_graph_with_faces

# Thirteen distinct rationals t = a / b, given as (a, b).
NODES = (
    (0, 1), (1, 1), (-1, 1), (2, 1), (-2, 1), (1, 2), (-1, 2),
    (3, 1), (-3, 1), (1, 3), (-1, 3), (4, 1), (-4, 1),
)

F = Fraction
# One mode of each conjugate pair. Value: ((Re A, Im A), (Re B, Im B)).
HALF_MODES: dict[tuple[int, int, int], tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]] = {
    (0, 0, 2): ((F(3114), F(3117)), (F(-228), F(-228))),
    (0, 2, 0): ((F(3114), F(3117)), (F(-228), F(-228))),
    (2, 0, 0): ((F(3114), F(3117)), (F(-228), F(-228))),
    (1, -1, -1): ((F(-7740), F(-7740)), (F(60), F(60))),
    (1, -1, 1): ((F(-7740), F(7740)), (F(60), F(-60))),
    (1, 1, -1): ((F(-7740), F(7740)), (F(60), F(-60))),
    (1, 1, 1): ((F(23760), F(-6840)), (F(-216), F(0))),
    (0, 2, -2): ((F(9, 2), F(0)), (F(0), F(0))),
    (0, 2, 2): ((F(3147, 2), F(-1566)), (F(-114), F(114))),
    (2, -2, 0): ((F(9, 2), F(0)), (F(0), F(0))),
    (2, 0, -2): ((F(9, 2), F(0)), (F(0), F(0))),
    (2, 0, 2): ((F(3147, 2), F(-1566)), (F(-114), F(114))),
    (2, 2, 0): ((F(3147, 2), F(-1566)), (F(-114), F(114))),
    (1, 1, 3): ((F(-180), F(-180)), (F(12), F(12))),
    (1, 3, 1): ((F(-180), F(-180)), (F(12), F(12))),
    (3, 1, 1): ((F(-180), F(-180)), (F(12), F(12))),
    (2, -2, -2): ((F(0), F(15, 4)), (F(0), F(0))),
    (2, -2, 2): ((F(0), F(-15, 4)), (F(0), F(0))),
    (2, 2, -2): ((F(0), F(-15, 4)), (F(0), F(0))),
    (2, 2, 2): ((F(-138), F(75, 4)), (F(0), F(0))),
}
CONSTANT_A = F(-27876)
CONSTANT_B = F(2052)

# Blocks are 2x2 complex matrices stored as 8 integers
# (re00, im00, re01, im01, re10, im10, re11, im11).
Block = tuple[int, int, int, int, int, int, int, int]


def _bmul(a: Block, b: Block) -> Block:
    a00r, a00i, a01r, a01i, a10r, a10i, a11r, a11i = a
    b00r, b00i, b01r, b01i, b10r, b10i, b11r, b11i = b
    return (
        a00r * b00r - a00i * b00i + a01r * b10r - a01i * b10i,
        a00r * b00i + a00i * b00r + a01r * b10i + a01i * b10r,
        a00r * b01r - a00i * b01i + a01r * b11r - a01i * b11i,
        a00r * b01i + a00i * b01r + a01r * b11i + a01i * b11r,
        a10r * b00r - a10i * b00i + a11r * b10r - a11i * b10i,
        a10r * b00i + a10i * b00r + a11r * b10i + a11i * b10r,
        a10r * b01r - a10i * b01i + a11r * b11r - a11i * b11i,
        a10r * b01i + a10i * b01r + a11r * b11i + a11i * b11r,
    )


def _badd(a: Block, b: Block) -> Block:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore[return-value]


def _bneg(a: Block) -> Block:
    return tuple(-x for x in a)  # type: ignore[return-value]


def _bdagger(a: Block) -> Block:
    return (a[0], -a[1], a[4], -a[5], a[2], -a[3], a[6], -a[7])


def _scaled_rotation(axis: int, cd: int, sd: int, scale: int) -> Block:
    """scale * D * (cos phi I - i sin phi sigma_axis), with cd = D cos, sd = D sin."""
    if axis == 0:
        blk = (cd, 0, 0, -sd, 0, -sd, cd, 0)
    elif axis == 1:
        blk = (cd, 0, -sd, 0, sd, 0, cd, 0)
    else:
        blk = (cd, -sd, 0, 0, 0, 0, cd, sd)
    return tuple(scale * x for x in blk)  # type: ignore[return-value]


def _scaled_blocks(m: int, nodes: list[tuple[int, int]], control: bool):
    ds = [a * a + b * b for a, b in nodes]
    big_l = ds[0] * ds[1] * ds[2]
    verts, edges, faces = sg_tree_graph_with_faces(m)
    n = len(verts)
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    blocks: dict[tuple[int, int], Block] = {}
    for x in range(n):
        d = degree[x] * big_l
        blocks[(x, x)] = (d, 0, 0, 0, 0, 0, d, 0)
    for i, (a, b, c) in enumerate(faces):
        axis = 2 if control else i % 3
        for (u, v), (na, nb), dj in zip(((a, b), (b, c), (c, a)), nodes, ds):
            cd, sd = nb * nb - na * na, 2 * na * nb
            blk = _scaled_rotation(axis, cd, sd, big_l // dj)
            blocks[(u, v)] = _bneg(blk)
            blocks[(v, u)] = _bneg(_bdagger(blk))
    neighbours: dict[int, list[int]] = {x: [x] for x in range(n)}
    for (x, y) in blocks:
        if x != y:
            neighbours[x].append(y)
    assert len(blocks) == n + 2 * len(edges)
    return n, big_l, blocks, neighbours


def _times_h(n, rows, blocks, nb):
    out = []
    for x in range(n):
        acc: dict[int, Block] = {}
        for z, hxz in rows[x].items():
            for y in nb[z]:
                term = _bmul(hxz, blocks[(z, y)])
                acc[y] = _badd(acc[y], term) if y in acc else term
        out.append(acc)
    return out


def trace_h6(m: int, nodes: list[tuple[int, int]], control: bool) -> Fraction:
    """Exact Tr(H^6) = sum over blocks of |(H^3)[x][y]|_F^2 (H Hermitian)."""
    n, big_l, blocks, nb = _scaled_blocks(m, nodes, control)
    rows1 = [{y: blocks[(x, y)] for y in nb[x]} for x in range(n)]
    rows2 = _times_h(n, rows1, blocks, nb)
    rows3 = _times_h(n, rows2, blocks, nb)
    total = 0
    for row in rows3:
        for blk in row.values():
            total += sum(e * e for e in blk)
    return Fraction(total, big_l**6)


def _zpow(c: Fraction, s: Fraction, k: int) -> tuple[Fraction, Fraction]:
    re, im = Fraction(1), Fraction(0)
    base = (c, s if k >= 0 else -s)
    for _ in range(abs(k)):
        re, im = re * base[0] - im * base[1], re * base[1] + im * base[0]
    return re, im


def predicted_delta6(m: int, nodes: list[tuple[int, int]]) -> Fraction:
    assert m >= 2
    cs = [
        (Fraction(b * b - a * a, a * a + b * b), Fraction(2 * a * b, a * a + b * b))
        for a, b in nodes
    ]
    level = Fraction(3) ** (m - 2)
    total = CONSTANT_A * level + CONSTANT_B
    for k, ((ar, ai), (br, bi)) in HALF_MODES.items():
        vr, vi = ar * level + br, ai * level + bi
        pr, pi = Fraction(1), Fraction(0)
        for (c, s), kj in zip(cs, k):
            zr, zi = _zpow(c, s, kj)
            pr, pi = pr * zr - pi * zi, pr * zi + pi * zr
        total += 2 * (vr * pr - vi * pi)
    return total


def certify_level(m: int) -> int:
    """Check Delta_6(m) exactly on the full 13^3 grid (m >= 2)."""
    checked = 0
    for nodes in product(NODES, repeat=3):
        nodes = list(nodes)
        delta = trace_h6(m, nodes, False) - trace_h6(m, nodes, True)
        assert delta == predicted_delta6(m, nodes), (m, nodes)
        checked += 1
    return checked


if __name__ == "__main__":
    import sys

    levels = [int(a) for a in sys.argv[1:]] or [2]
    for level in levels:
        count = certify_level(level)
        print(f"m={level}: exact identity verified on {count} grid points")
