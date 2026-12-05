"""Pendant neighbours of a corner can be lumped into one vertex with coupling sqrt(p).

Attach p pendant vertices w_1, ..., w_p to a corner v of the block (identity connection, D-degree q).
Let s = (e_{w_1} + ... + e_{w_p}) / sqrt(p). Then H maps s to q s - sqrt(p) e_v and v to ... - sqrt(p) s, and
the p - 1 vectors orthogonal to s in the leaf space are eigenvectors with eigenvalue q. Hence

    Tr(H^6) = Tr(H_lumped^6) + 2 (p - 1) q^6,

where H_lumped has one extra vertex s with diagonal entry q and coupling sqrt(p) to v. The second term
does not depend on the rotations and cancels in the defect, so the defect depends on p only through
the lumped model, which makes sense for every real p >= 0. In H_lumped^6 the vertex s is visited
through the edge (v, s) in pairs, so the dependence on p is polynomial. A defect needs at least four
A-steps (a 4-cycle with two designated edges), which leaves two steps: one excursion v -> s -> v and
no factor D at s. Together with the factor D_v = d + p that gives at most p^2 and no dependence on q.

This module checks numerically that the lumped model reproduces the weights
``sg_simplex_h6_corner_model.weights_pp`` for non-integer p (and the leaf model for integer p).

Uses numpy and the repository's graph modules.
"""

from __future__ import annotations

from itertools import combinations

import numpy as np

from computational.sg_simplex_h6_corner_model import _corners, weights_pp
from graph.sg_simplex_graph import sg_simplex_graph_with_cells

I2 = np.eye(2, dtype=complex)
PAULI = [
    np.array([[0, 1], [1, 0]], complex),
    np.array([[0, -1j], [1j, 0]], complex),
    np.array([[1, 0], [0, -1]], complex),
]


def rotation(axis, phi):
    sigma = axis[0] * PAULI[0] + axis[1] * PAULI[1] + axis[2] * PAULI[2]
    return np.cos(phi) * I2 - 1j * np.sin(phi) * sigma


def _tr6(h):
    # Some BLAS builds (Apple Accelerate) report spurious floating-point warnings in matmul.
    with np.errstate(all="ignore"):
        h2 = h @ h
        h3 = h2 @ h
        return float(np.trace(h3 @ h3).real)


def lumped_defect(d: int, phi: float, axes, p0: float, p1: float, q: float = 1.0) -> float:
    """Delta_6 of the isolated block with the pendant neighbours of the corners 0, 1 lumped."""
    verts, edges, cells = sg_simplex_graph_with_cells(d, 1)
    r = d + 1
    corner = _corners(cells, r)
    n = len(verts)
    extra = [(corner[0], p0), (corner[1], p1)]
    size = n + len(extra)
    results = []
    for control in (False, True):
        h = np.zeros((2 * size, 2 * size), dtype=complex)
        deg = np.zeros(size)
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        for k, (v, p) in enumerate(extra):
            deg[v] += p
            deg[n + k] = q
        for x in range(size):
            h[2 * x : 2 * x + 2, 2 * x : 2 * x + 2] = deg[x] * I2
        flux = {}
        for k, cell in enumerate(cells):
            flux[(cell[0], cell[1])] = rotation((0, 0, 1) if control else axes[k], phi)
        for a, b in edges:
            if (a, b) in flux:
                u = flux[(a, b)]
            elif (b, a) in flux:
                u = flux[(b, a)].conj().T
            else:
                u = I2
            h[2 * a : 2 * a + 2, 2 * b : 2 * b + 2] -= u
            h[2 * b : 2 * b + 2, 2 * a : 2 * a + 2] -= u.conj().T
        for k, (v, p) in enumerate(extra):
            s = n + k
            h[2 * v : 2 * v + 2, 2 * s : 2 * s + 2] -= np.sqrt(p) * I2
            h[2 * s : 2 * s + 2, 2 * v : 2 * v + 2] -= np.sqrt(p) * I2
        results.append(_tr6(h))
    return results[0] - results[1]


def formula_defect(d: int, phi: float, axes, p0: float, p1: float) -> float:
    c, s = np.cos(phi), np.sin(phi)
    w0, w1, w3 = weights_pp(d, p0, p1)
    g = lambda i, j: float(np.dot(axes[i], axes[j]))
    a0 = sum(w * (g(i, j) - 1) for (i, j), w in w0.items())
    a1 = sum(w * (g(i, j) - 1) for (i, j), w in w1.items())
    b3 = sum(w * float(np.linalg.det(np.array([axes[i], axes[j], axes[k]]))) for (i, j, k), w in w3.items())
    return 2 * a0 * s * s + 4 * a1 * c * s * s - 4 * b3 * s**3


def random_axes(r: int, seed: int):
    rng = np.random.default_rng(seed)
    v = rng.normal(size=(r, 3))
    return v / np.linalg.norm(v, axis=1)[:, None]


if __name__ == "__main__":
    worst = 0.0
    for d in (2, 3, 4):
        axes = random_axes(d + 1, d)
        for p0, p1, q in ((0.5, 0.0, 1.0), (2.5, 1.5, 3.0), (1.0, 3.0, 0.0), (0.0, 0.0, 2.0), (d, d, 1.0)):
            for phi in (0.3, 1.1, 2.2):
                err = abs(lumped_defect(d, phi, axes, p0, p1, q) - formula_defect(d, phi, axes, p0, p1))
                worst = max(worst, err)
    print("largest |lumped model - polynomial weights| over d = 2, 3, 4 and real p:", worst)
