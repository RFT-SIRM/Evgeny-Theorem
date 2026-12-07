import numpy as np
import pytest


def _blocks(nv, c, seed):
    rng = np.random.default_rng(seed)
    u = rng.normal(size=(nv, nv, c, c)) + 1j * rng.normal(size=(nv, nv, c, c))
    d = rng.normal(size=nv) + 1j * rng.normal(size=nv)
    return u, d


def _assemble(u):
    nv, _, c, _ = u.shape
    a = np.zeros((nv * c, nv * c), dtype=complex)
    for x in range(nv):
        for y in range(nv):
            a[x * c:(x + 1) * c, y * c:(y + 1) * c] = u[x, y]
    return a


def _tr_dd_aa(rep, a):
    # Tr(D D A A) with D = diag(rep), written without matrix products
    return np.einsum("i,ij,ji->", rep * rep, a, a)


def _tr_dada(rep, a):
    # Tr(D A D A) with D = diag(rep), written without matrix products
    return np.einsum("i,ij,j,ji->", rep, a, rep, a)


@pytest.mark.parametrize("nv,c,seed", [(3, 2, 0), (4, 2, 1), (5, 3, 2)])
def test_block_trace_formulas(nv, c, seed):
    u, d = _blocks(nv, c, seed)
    a = _assemble(u)
    rep = np.repeat(d, c)
    pair = lambda x, y: np.einsum("ab,ba->", u[x, y], u[y, x])
    s1 = sum(d[x] ** 2 * sum(pair(x, y) for y in range(nv)) for x in range(nv))
    s2 = sum(d[x] * d[y] * pair(x, y) for x in range(nv) for y in range(nv))
    assert abs(_tr_dd_aa(rep, a) - s1) < 1e-9
    assert abs(_tr_dada(rep, a) - s2) < 1e-9


def test_unitary_blocks_only_count_adjacency():
    nv, c = 5, 2
    rng = np.random.default_rng(7)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    u = np.zeros((nv, nv, c, c), dtype=complex)
    for x in range(nv):
        for y in range(x + 1, nv):
            if adj[x, y]:
                m = rng.normal(size=(c, c)) + 1j * rng.normal(size=(c, c))
                q, _ = np.linalg.qr(m)
                u[x, y] = q
                u[y, x] = q.conj().T
    d = rng.normal(size=nv)
    a = _assemble(u)
    rep = np.repeat(d, c)
    assert abs(_tr_dd_aa(rep, a) - c * np.sum(d**2 * adj.sum(axis=1))) < 1e-9
    assert abs(_tr_dada(rep, a) - c * np.sum(np.outer(d, d) * adj)) < 1e-9
