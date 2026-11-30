"""Exact certificate for the eighth-moment defect of the multiedge SU(2) operator.

Same model, axes, control and method as ``multiedge_p6_exact_certificate``
(see that module); here Tr(H^8) = sum over blocks of |(H^4)[x][y]|_F^2 and the
grid has 17 nodes per angle, because Tr(H^8) is a trigonometric polynomial of
degree at most 8 in each phi_j = theta_j / 2.

Statement certified (levels m >= 2)
-----------------------------------
    Delta_8(m; theta) = sum_k (A_k * 3**(m - 2) + B_k) * z_1^k1 z_2^k2 z_3^k3,
    z_j = exp(i phi_j),

over the modes of ``HALF_MODES`` together with their complex conjugates
(143 modes in total including the constant, all coefficients integers). Level
m = 1 does not obey this law and is not claimed. The statement for all m is the
recurrence Delta_8(m + 1) = 3 Delta_8(m) + const for m >= 2; it is checked here
only for the levels that are run (m = 2, 3 on the full grid; spot checks at
m = 4, 5), not proved for all m.

Uses only the standard library plus the repository's graph module.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

from computational.multiedge_p6_exact_certificate import (
    NODES as _NODES_13,
    _scaled_blocks,
    _times_h,
    _zpow,
)

NODES = _NODES_13 + ((2, 3), (-2, 3), (3, 2), (-3, 2))  # 17 distinct rationals

# One mode of each conjugate pair. Value: ((Re A, Im A), (Re B, Im B)).
HALF_MODES: dict[tuple[int, int, int], tuple[tuple[int, int], tuple[int, int]]] = {
    (0, 0, 2): ((323656, 324926), (-39972, -39970)),
    (0, 2, 0): ((323656, 324926), (-39972, -39970)),
    (2, 0, 0): ((323656, 324926), (-39972, -39970)),
    (1, -1, -1): ((-594300, -593068), (26580, 26560)),
    (1, -1, 1): ((-594300, 593068), (26580, -26560)),
    (1, 1, -1): ((-594300, 593068), (26580, -26560)),
    (1, 1, 1): ((1892772, -432684), (-96912, 12)),
    (0, 0, 4): ((6, 37), (0, -1)),
    (0, 2, -2): ((2190, 0), (-4, 0)),
    (0, 2, 2): ((169712, -166103), (-20002, 19999)),
    (0, 4, 0): ((6, 37), (0, -1)),
    (2, -2, 0): ((2190, 0), (-4, 0)),
    (2, 0, -2): ((2190, 0), (-4, 0)),
    (2, 0, 2): ((169712, -166103), (-20002, 19999)),
    (2, 2, 0): ((169712, -166103), (-20002, 19999)),
    (4, 0, 0): ((6, 37), (0, -1)),
    (1, -3, -1): ((-504, 56), (12, 0)),
    (1, -3, 1): ((-56, 616), (0, -8)),
    (1, -1, -3): ((-504, 56), (12, 0)),
    (1, -1, 3): ((-504, -56), (12, 0)),
    (1, 1, -3): ((-56, 616), (0, -8)),
    (1, 1, 3): ((-33992, -34104), (5536, 5536)),
    (1, 3, -1): ((-504, -56), (12, 0)),
    (1, 3, 1): ((-33992, -34104), (5536, 5536)),
    (3, -1, -1): ((-56, -616), (0, 8)),
    (3, -1, 1): ((-504, -56), (12, 0)),
    (3, 1, -1): ((-504, -56), (12, 0)),
    (3, 1, 1): ((-33992, -34104), (5536, 5536)),
    (0, 2, -4): ((-5, 5), (0, 0)),
    (0, 2, 4): ((20, 5), (-1, 0)),
    (0, 4, -2): ((-5, -5), (0, 0)),
    (0, 4, 2): ((20, 5), (-1, 0)),
    (2, -4, 0): ((-5, 5), (0, 0)),
    (2, -2, -2): ((4, 1832), (0, -2)),
    (2, -2, 2): ((4, -1832), (0, 2)),
    (2, 0, -4): ((-5, 5), (0, 0)),
    (2, 0, 4): ((20, 5), (-1, 0)),
    (2, 2, -2): ((4, -1832), (0, 2)),
    (2, 2, 2): ((-65862, 8790), (4026, 0)),
    (2, 4, 0): ((20, 5), (-1, 0)),
    (4, -2, 0): ((-5, -5), (0, 0)),
    (4, 0, -2): ((-5, -5), (0, 0)),
    (4, 0, 2): ((20, 5), (-1, 0)),
    (4, 2, 0): ((20, 5), (-1, 0)),
    (1, -3, -3): ((28, -308), (0, 4)),
    (1, -3, 3): ((28, -28), (0, 0)),
    (1, 3, -3): ((28, -28), (0, 0)),
    (1, 3, 3): ((-1652, 1372), (164, -160)),
    (3, -3, -1): ((28, 28), (0, 0)),
    (3, -3, 1): ((28, -28), (0, 0)),
    (3, -1, -3): ((28, 28), (0, 0)),
    (3, -1, 3): ((28, 308), (0, -4)),
    (3, 1, -3): ((28, -28), (0, 0)),
    (3, 1, 3): ((-1652, 1372), (164, -160)),
    (3, 3, -1): ((28, 308), (0, -4)),
    (3, 3, 1): ((-1652, 1372), (164, -160)),
    (0, 4, 4): ((-1, -6), (0, 0)),
    (2, -4, -2): ((-3, -4), (0, 0)),
    (2, -4, 2): ((1, 0), (0, 0)),
    (2, -2, -4): ((-3, -4), (0, 0)),
    (2, -2, 4): ((-3, 4), (0, 0)),
    (2, 2, -4): ((1, 0), (0, 0)),
    (2, 2, 4): ((61, 59), (-8, -7)),
    (2, 4, -2): ((-3, 4), (0, 0)),
    (2, 4, 2): ((61, 59), (-8, -7)),
    (4, -2, -2): ((1, 0), (0, 0)),
    (4, -2, 2): ((-3, 4), (0, 0)),
    (4, 0, 4): ((-1, -6), (0, 0)),
    (4, 2, -2): ((-3, 4), (0, 0)),
    (4, 2, 2): ((61, 59), (-8, -7)),
    (4, 4, 0): ((-1, -6), (0, 0)),
}
CONSTANT_A = -2842194
CONSTANT_B = 351876


def trace_h8(m: int, nodes: list[tuple[int, int]], control: bool) -> Fraction:
    """Exact Tr(H^8) = sum over blocks of |(H^4)[x][y]|_F^2 (H Hermitian)."""
    n, big_l, blocks, nb = _scaled_blocks(m, nodes, control)
    rows = [{y: blocks[(x, y)] for y in nb[x]} for x in range(n)]
    for _ in range(3):
        rows = _times_h(n, rows, blocks, nb)
    total = 0
    for row in rows:
        for blk in row.values():
            total += sum(e * e for e in blk)
    return Fraction(total, big_l**8)


def predicted_delta8(m: int, nodes: list[tuple[int, int]]) -> Fraction:
    assert m >= 2
    cs = [
        (Fraction(b * b - a * a, a * a + b * b), Fraction(2 * a * b, a * a + b * b))
        for a, b in nodes
    ]
    level = 3 ** (m - 2)
    total = Fraction(CONSTANT_A * level + CONSTANT_B)
    for k, ((ar, ai), (br, bi)) in HALF_MODES.items():
        vr, vi = ar * level + br, ai * level + bi
        pr, pi = Fraction(1), Fraction(0)
        for (c, s), kj in zip(cs, k):
            zr, zi = _zpow(c, s, kj)
            pr, pi = pr * zr - pi * zi, pr * zi + pi * zr
        total += 2 * (vr * pr - vi * pi)
    return total


def certify_level(m: int) -> int:
    """Check Delta_8(m) exactly on the full 17^3 grid (m >= 2)."""
    checked = 0
    for nodes in product(NODES, repeat=3):
        nodes = list(nodes)
        delta = trace_h8(m, nodes, False) - trace_h8(m, nodes, True)
        assert delta == predicted_delta8(m, nodes), (m, nodes)
        checked += 1
    return checked


if __name__ == "__main__":
    import sys

    levels = [int(a) for a in sys.argv[1:]] or [2]
    for level in levels:
        count = certify_level(level)
        print(f"m={level}: exact identity verified on {count} grid points")
