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


def _unit(r):
    v = np.zeros(3)
    v[r % 3] = 1.0
    return v


def pair_count(n):
    return sum(
        1
        for i in range(n)
        for j in range(n)
        if i % 3 != j % 3 and not ((i == 0 and j == 1) or (i == 1 and j == 0))
    )


def _tr4(a, rep):
    h = np.diag(rep) - a
    h2 = np.einsum("ij,jk->ik", h, h)
    return np.einsum("ij,ji->", h2, h2)


@pytest.mark.parametrize("d,m,seed", [(2, 1, 0), (2, 2, 1), (2, 3, 2), (3, 2, 3), (4, 2, 4)])
def test_defect_with_x_y_z_axes_by_cell_index(d, m, seed):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    n = d + 1
    rng = np.random.default_rng(seed)
    theta = 0.9
    nv = len(V)
    adj = np.zeros((nv, nv), dtype=bool)
    for a, b in E:
        adj[a, b] = adj[b, a] = True
    directed = {(cell[0], cell[1]): c for c, cell in enumerate(cells)}
    cax = np.array([0.0, 0.0, 1.0])

    def matrix(axis_of_cell):
        a = np.zeros((2 * nv, 2 * nv), dtype=complex)
        for x in range(nv):
            for y in range(nv):
                if not adj[x, y]:
                    continue
                if (x, y) in directed:
                    blk = _rotation(axis_of_cell(directed[(x, y)]), theta)
                elif (y, x) in directed:
                    blk = _rotation(axis_of_cell(directed[(y, x)]), theta).conj().T
                else:
                    blk = np.eye(2, dtype=complex)
                a[2 * x:2 * x + 2, 2 * y:2 * y + 2] = blk
        return a

    rep = np.repeat(rng.normal(size=nv) + 1j * rng.normal(size=nv), 2)
    lhs = _tr4(matrix(lambda c: _unit(c)), rep) - _tr4(matrix(lambda c: cax), rep)
    rhs = -8 * n ** (m - 1) * pair_count(n) * np.sin(theta / 2) ** 2
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))
    if d >= 2:
        assert abs(lhs) > 1e-6
