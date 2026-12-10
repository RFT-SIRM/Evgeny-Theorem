import numpy as np
import pytest

from graph.sg_simplex_graph import sg_simplex_graph_with_cells

SIGMA = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]


def _rotation(axis, theta):
    return np.cos(theta / 2) * np.eye(2) - 1j * np.sin(theta / 2) * sum(
        a * s for a, s in zip(axis, SIGMA)
    )


def _axis(rng):
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def _tr4(a, rep):
    h = np.diag(rep) - a
    h2 = np.einsum("ij,jk->ik", h, h)
    return np.einsum("ij,ji->", h2, h2)


@pytest.mark.parametrize("d,m,seed", [(2, 2, 0), (2, 3, 1), (3, 2, 2), (3, 3, 3), (1, 3, 4)])
def test_defect_of_the_glued_graph_is_four_times_the_sum_over_blocks(d, m, seed):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    n = d + 1
    rng = np.random.default_rng(seed)
    theta = 1.1
    nv = len(V)
    cell_axis = [_axis(rng) for _ in range(len(cells))]
    cax = _axis(rng)
    adj = np.zeros((nv, nv), dtype=bool)
    for a, b in E:
        adj[a, b] = adj[b, a] = True
    directed = {(cell[0], cell[1]): c for c, cell in enumerate(cells)}

    def block(x, y, rot):
        if (x, y) in directed:
            return rot(directed[(x, y)])
        if (y, x) in directed:
            return rot(directed[(y, x)]).conj().T
        return np.eye(2, dtype=complex) if adj[x, y] else np.zeros((2, 2), dtype=complex)

    def matrix(rot):
        a = np.zeros((2 * nv, 2 * nv), dtype=complex)
        for x in range(nv):
            for y in range(nv):
                if adj[x, y]:
                    a[2 * x:2 * x + 2, 2 * y:2 * y + 2] = block(x, y, rot)
        return a

    dvec = rng.normal(size=nv) + 1j * rng.normal(size=nv)
    rep = np.repeat(dvec, 2)
    lhs = _tr4(matrix(lambda c: _rotation(cell_axis[c], theta)), rep) - _tr4(
        matrix(lambda c: _rotation(cax, theta)), rep
    )
    s2 = np.sin(theta / 2) ** 2
    rhs = 0.0
    for b in range(len(cells) // n):
        for i in range(n):
            for j in range(n):
                if i != j and not ((i == 0 and j == 1) or (i == 1 and j == 0)):
                    ni, nj = cell_axis[n * b + i], cell_axis[n * b + j]
                    rhs += -2 * s2 * (1 - float(np.dot(ni, nj)))
    rhs *= 4
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))
