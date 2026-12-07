import numpy as np
import pytest


def _model(nv, c, seed):
    rng = np.random.default_rng(seed)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    # designated directed edges: pick a random orientation on a random subset of edges
    des = np.zeros((nv, nv), dtype=bool)
    for x in range(nv):
        for y in range(x + 1, nv):
            if adj[x, y] and rng.random() < 0.5:
                if rng.random() < 0.5:
                    des[x, y] = True
                else:
                    des[y, x] = True
    rot = np.zeros((nv, nv, c, c), dtype=complex)
    for x in range(nv):
        for y in range(nv):
            if des[x, y]:
                rot[x, y], _ = np.linalg.qr(rng.normal(size=(c, c)) + 1j * rng.normal(size=(c, c)))
    return adj, des, rot


def _block(adj, des, rot, x, y):
    c = rot.shape[-1]
    if des[x, y]:
        return rot[x, y]
    if des[y, x]:
        return rot[y, x].conj().T
    if adj[x, y]:
        return np.eye(c, dtype=complex)
    return np.zeros((c, c), dtype=complex)


@pytest.mark.parametrize("nv,c,seed", [(4, 2, 0), (6, 2, 1), (5, 3, 2)])
def test_model_blocks_are_unitary_on_edges_with_zero_diagonal(nv, c, seed):
    adj, des, rot = _model(nv, c, seed)
    for x in range(nv):
        assert np.allclose(_block(adj, des, rot, x, x), 0)
        for y in range(nv):
            prod = np.einsum("ab,bc->ac", _block(adj, des, rot, x, y), _block(adj, des, rot, y, x))
            assert np.allclose(prod, adj[x, y] * np.eye(c))
