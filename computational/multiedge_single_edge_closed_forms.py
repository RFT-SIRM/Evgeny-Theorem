"""Single-flux-edge closed forms in the geometric orientation, certified exactly.

The multiedge operator with angles (theta, 0, 0) puts a rotation only on the side
face[0] -> face[1] of every face and the identity on the other two sides. That is
the one-flux-edge operator with the *geometric* edge direction (always the +x
direction), which differs from the vertex-index direction used by
``src/operators/operators.py`` and by the theorems in ``docs/HIGHER_MOMENTS.md``
(see ``docs/ORIENTATION_NOTE.md`` and ``docs/MULTIEDGE_COMPARISON.md``).

With c = cos(theta/2), s = sin(theta/2) and the X, Y, Z axes assigned by face
index modulo 3, for every level m >= 2 (m >= 1 for p = 4):

    p = 4:  Delta_m = -32 * 3**(m-1) * s**2
    p = 6:  Delta_m = 3**(m-2) * A6 + B6
            A6 = -1440 s^3 + s^2 (1440 c - 24528)
            B6 =    96 s^3 + s^2 (1824 - 96 c)
    p = 8:  Delta_m = 3**(m-2) * A8 + B8
            A8 = 1440 s^4 + s^3 (1472 c - 251776) + s^2 (305536 c - 2408448)
            B8 = -160 s^4 + s^3 (41728 - 128 c) + s^2 (304064 - 47104 c)

These are the specialisation to (theta, 0, 0) of the Fourier tables certified in
``multiedge_p{4,6,8}_exact_certificate``. Here every statement is re-checked
exactly (integer / Fraction arithmetic) at rational values of (c, s) on the
circle, for the levels listed in ``LEVELS``. This is a finite exact check, not a
proof for all m.
"""

from __future__ import annotations

from fractions import Fraction

from computational import multiedge_p4_exact_certificate as cert4
from computational import multiedge_p6_exact_certificate as cert6
from computational import multiedge_p8_exact_certificate as cert8

LEVELS = (2, 3, 4, 5)
ZERO_NODE = (0, 1)  # t = 0: cos(phi) = 1, sin(phi) = 0, i.e. angle 0


def cs_of(node: tuple[int, int]) -> tuple[Fraction, Fraction]:
    a, b = node
    d = a * a + b * b
    return Fraction(b * b - a * a, d), Fraction(2 * a * b, d)


def closed_form(p: int, m: int, c: Fraction, s: Fraction) -> Fraction:
    if p == 4:
        return -32 * 3 ** (m - 1) * s**2
    k = 3 ** (m - 2)
    if p == 6:
        a = -1440 * s**3 + s**2 * (1440 * c - 24528)
        b = 96 * s**3 + s**2 * (1824 - 96 * c)
    elif p == 8:
        a = 1440 * s**4 + s**3 * (1472 * c - 251776) + s**2 * (305536 * c - 2408448)
        b = -160 * s**4 + s**3 * (41728 - 128 * c) + s**2 * (304064 - 47104 * c)
    else:
        raise ValueError(p)
    return k * a + b


def exact_defect(p: int, m: int, node: tuple[int, int]) -> Fraction:
    nodes = [node, ZERO_NODE, ZERO_NODE]
    if p == 4:
        cs = [cs_of(n) for n in nodes]
        return cert4.trace_h4(m, cs, False) - cert4.trace_h4(m, cs, True)
    if p == 6:
        return cert6.trace_h6(m, nodes, False) - cert6.trace_h6(m, nodes, True)
    return cert8.trace_h8(m, nodes, False) - cert8.trace_h8(m, nodes, True)


def certify(p: int, levels=LEVELS) -> int:
    nodes = cert8.NODES if p == 8 else cert6.NODES
    checked = 0
    for m in levels:
        if p != 4 and m < 2:
            continue
        for node in nodes:
            c, s = cs_of(node)
            assert exact_defect(p, m, node) == closed_form(p, m, c, s), (p, m, node)
            checked += 1
    return checked


if __name__ == "__main__":
    for p in (4, 6, 8):
        print(f"p={p}: exact identity verified at {certify(p)} (m, node) pairs")
