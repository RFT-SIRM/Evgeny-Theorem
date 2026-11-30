"""Exact certificate for the fourth-moment defect of the multiedge SU(2) operator.

Model (kept separate from the one-flux-edge model)
--------------------------------------------------
Level-m Sierpinski tree graph with elementary faces (a, b, c) taken from
``graph.sg_graph.sg_tree_graph_with_faces`` in traversal order i = 0, 1, ...
Every directed side of every face carries an SU(2) rotation:

    a -> b : angle theta_1,   b -> c : angle theta_2,   c -> a : angle theta_3

about the axis X, Y, Z according to i mod 3 (same axis on the three sides of a
face). The reverse direction carries the adjoint. The operator is

    H = D - A,   D = degree * identity,   A[x, y] = U(x -> y).

The control operator uses the same angles with the Z axis on every face. The
defect is

    Delta_4(m; theta) = Tr(H^4) - Tr(H_control^4).

Statement certified
-------------------
With phi_j = theta_j / 2 and z_j = exp(i phi_j),

    Delta_4(m; theta) = 3**(m - 1) * P(theta)

    P = -36 + 2 Re sum_k v_k z_1^k1 z_2^k2 z_3^k3,

over the nine modes listed in ``MODES``. Written out,

    P = -36 + 8 sum_j (cos th_j - sin th_j)
        + 4 sum_{j<k} (cos(th_j + th_k) + sin(th_j + th_k))
        + 144 cos(Th/2) + 48 sin(Th/2)
        - 48 sum_psi (cos psi + sin psi),

with Th = th_1 + th_2 + th_3 and psi running over
(th_i + th_j - th_k) / 2 for {i, j, k} = {1, 2, 3}.

Why a finite grid is a proof for each fixed level m
---------------------------------------------------
Tr(H^4) is a sum of products of at most four matrix entries, so for fixed m it
is a trigonometric polynomial of degree at most 4 in each phi_j. Such a
polynomial in three variables has 9**3 coefficients and is determined by its
values on any product grid of 9 distinct nodes per variable. The nodes used
here are phi = 2 arctan(t) for nine distinct rationals t, which have
cos phi = (1 - t^2) / (1 + t^2) and sin phi = 2t / (1 + t^2) exactly. All
arithmetic is exact (Fractions), so equality on the grid gives the identity for
all real angles at that level. The statement for all m is the recurrence
Delta_4(m + 1) = 3 Delta_4(m) with the m-independent solution above; it is
checked here for the levels that are run (m = 1, 2, 3, 4 were run exactly), not
proved for all m.

Uses only the standard library plus the repository's graph module.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

from graph.sg_graph import sg_tree_graph_with_faces

# Gaussian rational stored as (re, im).
G = tuple[Fraction, Fraction]
ZERO: G = (Fraction(0), Fraction(0))
ONE: G = (Fraction(1), Fraction(0))

# Nine distinct rationals; phi = 2 * arctan(t) gives nine distinct nodes.
NODES = (
    Fraction(0),
    Fraction(1),
    Fraction(-1),
    Fraction(2),
    Fraction(-2),
    Fraction(1, 2),
    Fraction(-1, 2),
    Fraction(3),
    Fraction(-3),
)

# One of each conjugate pair of Fourier modes of P; the other mode is the
# complex conjugate. Values are Gaussian integers (re, im).
MODES: dict[tuple[int, int, int], tuple[int, int]] = {
    (2, 0, 0): (4, 4),
    (0, 2, 0): (4, 4),
    (0, 0, 2): (4, 4),
    (1, -1, -1): (-24, -24),
    (1, -1, 1): (-24, 24),
    (1, 1, -1): (-24, 24),
    (1, 1, 1): (72, -24),
    (0, 2, 2): (2, -2),
    (2, 0, 2): (2, -2),
    (2, 2, 0): (2, -2),
}
CONSTANT_MODE = -36


def _add(a: G, b: G) -> G:
    return (a[0] + b[0], a[1] + b[1])


def _mul(a: G, b: G) -> G:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _conj(a: G) -> G:
    return (a[0], -a[1])


def _neg(a: G) -> G:
    return (-a[0], -a[1])


Block = tuple[G, G, G, G]  # row-major 2x2


def _bmul(a: Block, b: Block) -> Block:
    return (
        _add(_mul(a[0], b[0]), _mul(a[1], b[2])),
        _add(_mul(a[0], b[1]), _mul(a[1], b[3])),
        _add(_mul(a[2], b[0]), _mul(a[3], b[2])),
        _add(_mul(a[2], b[1]), _mul(a[3], b[3])),
    )


def _badd(a: Block, b: Block) -> Block:
    return tuple(_add(x, y) for x, y in zip(a, b))  # type: ignore[return-value]


def _bdagger(a: Block) -> Block:
    return (_conj(a[0]), _conj(a[2]), _conj(a[1]), _conj(a[3]))


def _bneg(a: Block) -> Block:
    return tuple(_neg(x) for x in a)  # type: ignore[return-value]


def rotation(axis: int, c: Fraction, s: Fraction) -> Block:
    """exp(-i phi sigma_axis) with cos phi = c, sin phi = s; axis 0,1,2 = X,Y,Z.

    The full rotation angle is theta = 2 phi, matching su2_rotation(axis, theta)
    = cos(theta/2) I - i sin(theta/2) sigma.
    """
    z = ZERO
    cc: G = (c, Fraction(0))
    if axis == 0:  # c I - i s sigma_x
        mis: G = (Fraction(0), -s)
        return (cc, mis, mis, cc)
    if axis == 1:  # c I - i s sigma_y
        return (cc, (-s, Fraction(0)), (s, Fraction(0)), cc)
    return ((c, -s), z, z, (c, s))  # c I - i s sigma_z


def _node(t: Fraction) -> tuple[Fraction, Fraction]:
    den = 1 + t * t
    return ((1 - t * t) / den, 2 * t / den)


def _build_blocks(m: int, cs: list[tuple[Fraction, Fraction]], control: bool):
    verts, edges, faces = sg_tree_graph_with_faces(m)
    n = len(verts)
    blocks: dict[tuple[int, int], Block] = {}
    degree = [0] * n
    for a, b in edges:
        degree[a] += 1
        degree[b] += 1
    identity: Block = (ONE, ZERO, ZERO, ONE)
    for x in range(n):
        blocks[(x, x)] = tuple(  # type: ignore[assignment]
            (Fraction(degree[x]) * e[0], Fraction(degree[x]) * e[1])
            for e in identity
        )
    for i, (a, b, c) in enumerate(faces):
        axis = 2 if control else i % 3
        for (u, v), (cj, sj) in zip(((a, b), (b, c), (c, a)), cs):
            u_block = rotation(axis, cj, sj)
            blocks[(u, v)] = _bneg(u_block)
            blocks[(v, u)] = _bneg(_bdagger(u_block))
    neighbours: dict[int, list[int]] = {x: [x] for x in range(n)}
    for (x, y) in blocks:
        if x != y:
            neighbours[x].append(y)
    assert len(blocks) == n + 2 * len(edges)
    return n, blocks, neighbours


def trace_h4(m: int, cs: list[tuple[Fraction, Fraction]], control: bool) -> Fraction:
    """Exact Tr(H^4) = sum over blocks of |(H^2)[x][y]|_F^2 (H Hermitian)."""
    n, blocks, nb = _build_blocks(m, cs, control)
    total = Fraction(0)
    for x in range(n):
        acc: dict[int, Block] = {}
        for z in nb[x]:
            hxz = blocks[(x, z)]
            for y in nb[z]:
                term = _bmul(hxz, blocks[(z, y)])
                acc[y] = _badd(acc[y], term) if y in acc else term
        for blk in acc.values():
            for e in blk:
                total += e[0] * e[0] + e[1] * e[1]
    return total


def predicted_p(cs: list[tuple[Fraction, Fraction]]) -> Fraction:
    zs = [(c, s) for c, s in cs]
    total = Fraction(CONSTANT_MODE)
    for k, v in MODES.items():
        term: G = (Fraction(v[0]), Fraction(v[1]))
        for zj, kj in zip(zs, k):
            base = zj if kj >= 0 else _conj(zj)
            for _ in range(abs(kj)):
                term = _mul(term, base)
        total += 2 * term[0]
    return total


def certify_level(m: int) -> int:
    """Check Delta_4(m) = 3**(m-1) * P exactly on the full 9^3 grid."""
    checked = 0
    for t1, t2, t3 in product(NODES, repeat=3):
        cs = [_node(t1), _node(t2), _node(t3)]
        delta = trace_h4(m, cs, False) - trace_h4(m, cs, True)
        assert delta == 3 ** (m - 1) * predicted_p(cs), (m, t1, t2, t3)
        checked += 1
    return checked


if __name__ == "__main__":
    import sys

    levels = [int(a) for a in sys.argv[1:]] or [1, 2]
    for level in levels:
        count = certify_level(level)
        print(f"m={level}: exact identity verified on {count} grid points")
