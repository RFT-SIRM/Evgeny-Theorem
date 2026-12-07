import numpy as np
import pytest


def _family(adj, c, rng):
    nv = adj.shape[0]
    u = np.zeros((nv, nv, c, c), dtype=complex)
    for x in range(nv):
        for y in range(x + 1, nv):
            if adj[x, y]:
                q, _ = np.linalg.qr(rng.normal(size=(c, c)) + 1j * rng.normal(size=(c, c)))
                u[x, y] = q
                u[y, x] = q.conj().T
    return u


def _assemble(u):
    nv, _, c, _ = u.shape
    a = np.zeros((nv * c, nv * c), dtype=complex)
    for x in range(nv):
        for y in range(nv):
            a[x * c:(x + 1) * c, y * c:(y + 1) * c] = u[x, y]
    return a


def _tr4_h(a, rep):
    h = np.diag(rep) - a
    return np.einsum("ij,jk,kl,li->", h, h, h, h)


@pytest.mark.parametrize("nv,c,seed", [(4, 2, 0), (6, 2, 3), (5, 3, 5)])
def test_defect_is_triangle_plus_nondegenerate_four_walk_sum(nv, c, seed):
    rng = np.random.default_rng(seed)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    u, v = _family(adj, c, rng), _family(adj, c, rng)
    d = rng.normal(size=nv) + 1j * rng.normal(size=nv)
    rep = np.repeat(d, c)
    lhs = _tr4_h(_assemble(u), rep) - _tr4_h(_assemble(v), rep)

    t3 = lambda f, x, y, z: np.einsum("ab,bc,ca->", f[x, y], f[y, z], f[z, x])
    t4 = lambda f, x, y, z, w: np.einsum("ab,bc,cd,da->", f[x, y], f[y, z], f[z, w], f[w, x])
    r = range(nv)
    tri = sum(d[x] * (t3(u, x, y, z) - t3(v, x, y, z)) for x in r for z in r for y in r)
    four = sum(
        t4(u, x, y, z, w) - t4(v, x, y, z, w)
        for x in r for w in r for z in r for y in r
        if x != z and y != w
    )
    assert abs(lhs - (-4 * tri + four)) < 1e-8 * max(1.0, abs(lhs))
