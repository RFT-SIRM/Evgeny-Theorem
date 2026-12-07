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


@pytest.mark.parametrize("nv,c,seed", [(3, 2, 0), (4, 2, 1), (4, 3, 2)])
def test_cube_and_fourth_power_as_walk_sums(nv, c, seed):
    u, d = _blocks(nv, c, seed)
    a = _assemble(u)
    rep = np.repeat(d, c)
    tr_da3 = np.einsum("i,ij,jk,ki->", rep, a, a, a)
    walks3 = sum(
        d[x] * np.einsum("ab,bc,ca->", u[x, y], u[y, z], u[z, x])
        for x in range(nv) for z in range(nv) for y in range(nv)
    )
    assert abs(tr_da3 - walks3) < 1e-8
    tr_a4 = np.einsum("ij,jk,kl,li->", a, a, a, a)
    walks4 = sum(
        np.einsum("ab,bc,cd,da->", u[x, y], u[y, z], u[z, w], u[w, x])
        for x in range(nv) for w in range(nv) for z in range(nv) for y in range(nv)
    )
    assert abs(tr_a4 - walks4) < 1e-8


def test_backtracking_walks_ignore_the_rotations():
    nv, c = 5, 2
    rng = np.random.default_rng(11)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    u = np.zeros((nv, nv, c, c), dtype=complex)
    for x in range(nv):
        for y in range(x + 1, nv):
            if adj[x, y]:
                q, _ = np.linalg.qr(rng.normal(size=(c, c)) + 1j * rng.normal(size=(c, c)))
                u[x, y] = q
                u[y, x] = q.conj().T
    for x in range(nv):
        for y in range(nv):
            for w in range(nv):
                t = np.einsum("ab,bc,cd,da->", u[x, y], u[y, x], u[x, w], u[w, x])
                assert abs(t - c * adj[x, y] * adj[x, w]) < 1e-9
                t2 = np.einsum("ab,bc,cd,da->", u[x, y], u[y, w], u[w, y], u[y, x])
                assert abs(t2 - c * adj[y, w] * adj[x, y]) < 1e-9
