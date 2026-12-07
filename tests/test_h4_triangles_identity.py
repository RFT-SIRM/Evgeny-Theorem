import numpy as np
import pytest

SIGMA = [
    np.array([[0, 1], [1, 0]], dtype=complex),
    np.array([[0, -1j], [1j, 0]], dtype=complex),
    np.array([[1, 0], [0, -1]], dtype=complex),
]


def _rotation(axis, phi):
    return np.cos(phi) * np.eye(2) - 1j * np.sin(phi) * sum(a * s for a, s in zip(axis, SIGMA))


def _axis(rng):
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def _model(nv, seed):
    rng = np.random.default_rng(seed)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    edges = [(a, b) for a in range(nv) for b in range(a + 1, nv) if adj[a, b]]
    rng.shuffle(edges)
    undirected, des = set(), set()
    for a, b in edges:
        # no triangle may contain two designated edges
        clash = any(
            adj[a, c] and adj[b, c]
            and ((min(a, c), max(a, c)) in undirected or (min(b, c), max(b, c)) in undirected)
            for c in range(nv)
        )
        if not clash and rng.random() < 0.7:
            undirected.add((a, b))
            des.add((a, b) if rng.random() < 0.5 else (b, a))
    phi = 0.7
    rot = {e: _rotation(_axis(rng), phi) for e in des}
    rot2 = {e: _rotation(_axis(rng), phi) for e in des}
    return rng, adj, des, rot, rot2


def _block(adj, des, rot, x, y):
    if (x, y) in des:
        return rot[(x, y)]
    if (y, x) in des:
        return rot[(y, x)].conj().T
    return np.eye(2, dtype=complex) if adj[x, y] else np.zeros((2, 2), dtype=complex)


@pytest.mark.parametrize("nv,seed", [(5, 0), (6, 1), (7, 5)])
def test_triangle_terms_vanish_and_defect_is_the_four_walk_sum(nv, seed):
    rng, adj, des, rot, rot2 = _model(nv, seed)
    r = range(nv)
    b = lambda f, x, y: _block(adj, des, f, x, y)
    t3 = lambda f, x, y, z: np.einsum("ab,bc,ca->", b(f, x, y), b(f, y, z), b(f, z, x))
    t4 = lambda f, x, y, z, w: np.einsum(
        "ab,bc,cd,da->", b(f, x, y), b(f, y, z), b(f, z, w), b(f, w, x)
    )
    assert max(abs(t3(rot, x, y, z) - t3(rot2, x, y, z)) for x in r for y in r for z in r) < 1e-12

    d = rng.normal(size=nv) + 1j * rng.normal(size=nv)
    rep = np.repeat(d, 2)

    def tr4_h(f):
        a = np.zeros((2 * nv, 2 * nv), dtype=complex)
        for x in r:
            for y in r:
                a[2 * x:2 * x + 2, 2 * y:2 * y + 2] = b(f, x, y)
        h = np.diag(rep) - a
        return np.einsum("ij,jk,kl,li->", h, h, h, h)

    lhs = tr4_h(rot) - tr4_h(rot2)
    rhs = sum(
        t4(rot, x, y, z, w) - t4(rot2, x, y, z, w)
        for x in r for w in r for z in r for y in r
        if x != z and y != w
    )
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))
