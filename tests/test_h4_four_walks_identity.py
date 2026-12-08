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
    """Random graph with designated edges: no triangle and no non-degenerate 4-cycle has two
    consecutive designated edges."""
    rng = np.random.default_rng(seed)
    adj = np.triu((rng.random((nv, nv)) < 0.6).astype(float), 1)
    adj = adj + adj.T
    edges = [(a, b) for a in range(nv) for b in range(a + 1, nv) if adj[a, b]]
    rng.shuffle(edges)
    chosen = []

    def allowed(a, b):
        for c in range(nv):
            if adj[a, c] and adj[b, c]:
                if any(set(e) == {a, c} or set(e) == {b, c} for e in chosen):
                    return False
        for v, o in ((a, b), (b, a)):
            for e in chosen:
                if v in e:
                    c = e[0] if e[1] == v else e[1]
                    if adj[o, c]:
                        return False
                    if any(w != v and adj[o, w] and adj[c, w] for w in range(nv)):
                        return False
        return True

    des = set()
    for a, b in edges:
        if allowed(a, b) and rng.random() < 0.8:
            chosen.append((a, b))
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


@pytest.mark.parametrize("nv,seed", [(7, 0), (8, 1), (8, 4)])
def test_four_walk_classification_and_total_defect(nv, seed):
    rng, adj, des, rot, rot2 = _model(nv, seed)
    r = range(nv)
    b = lambda f, x, y: _block(adj, des, f, x, y)
    dd = lambda p, q: (p, q) in des or (q, p) in des
    t4 = lambda f, x, y, z, w: np.einsum(
        "ab,bc,cd,da->", b(f, x, y), b(f, y, z), b(f, z, w), b(f, w, x)
    )
    pair = lambda f, p, q, s, t: np.einsum("ab,ba->", b(f, p, q), b(f, s, t))

    total = 0
    for x in r:
        for y in r:
            for z in r:
                for w in r:
                    if x == z or y == w:
                        continue
                    local = t4(rot, x, y, z, w) - t4(rot2, x, y, z, w)
                    if adj[y, z] and adj[w, x] and dd(x, y) and dd(z, w):
                        pred = pair(rot, x, y, z, w) - pair(rot2, x, y, z, w)
                    elif adj[x, y] and adj[z, w] and dd(y, z) and dd(w, x):
                        pred = pair(rot, y, z, w, x) - pair(rot2, y, z, w, x)
                    else:
                        pred = 0
                    assert abs(local - pred) < 1e-9
                    total += pred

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
    assert abs(lhs - total) < 1e-8 * max(1.0, abs(lhs))
