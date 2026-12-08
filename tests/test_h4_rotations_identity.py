import numpy as np
import pytest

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


def _build(nv, seed):
    """Random graph with designated edges satisfying the triangle and consecutive-edge conditions,
    and an orientation of the designated edges satisfying the along/against condition."""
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

    for a, b in edges:
        if allowed(a, b) and rng.random() < 0.8:
            chosen.append((a, b))
    cax = _axis(rng)
    r = range(nv)
    for _ in range(300):
        des = {(a, b) if rng.random() < 0.5 else (b, a) for a, b in chosen}
        dd = lambda p, q: (p, q) in des or (q, p) in des
        ok = True
        for x in r:
            for y in r:
                for z in r:
                    for w in r:
                        if x == z or y == w:
                            continue
                        if not (adj[x, y] and adj[y, z] and adj[z, w] and adj[w, x]):
                            continue
                        if dd(x, y) and dd(z, w):
                            if not (((x, y) in des and (w, z) in des)
                                    or ((y, x) in des and (z, w) in des)):
                                ok = False
        if ok:
            ax = {e: _axis(rng) for e in des}
            return rng, adj, des, ax, cax
    raise AssertionError("no admissible orientation found")


@pytest.mark.parametrize("seed", [0, 2, 5])
def test_defect_is_sum_of_axis_terms(seed):
    nv, theta = 7, 1.1
    rng, adj, des, ax, cax = _build(nv, seed)
    r = range(nv)
    dd = lambda p, q: (p, q) in des or (q, p) in des

    def block(rot, x, y):
        if (x, y) in des:
            return rot(x, y)
        if (y, x) in des:
            return rot(y, x).conj().T
        return np.eye(2, dtype=complex) if adj[x, y] else np.zeros((2, 2), dtype=complex)

    d = rng.normal(size=nv) + 1j * rng.normal(size=nv)
    rep = np.repeat(d, 2)

    def tr4_h(rot):
        a = np.zeros((2 * nv, 2 * nv), dtype=complex)
        for x in r:
            for y in r:
                a[2 * x:2 * x + 2, 2 * y:2 * y + 2] = block(rot, x, y)
        h = np.diag(rep) - a
        return np.einsum("ij,jk,kl,li->", h, h, h, h)

    lhs = tr4_h(lambda x, y: _rotation(ax[(x, y)], theta)) - tr4_h(
        lambda x, y: _rotation(cax, theta)
    )
    des_axis = lambda p, q: ax[(p, q)] if (p, q) in des else ax[(q, p)]
    s2 = np.sin(theta / 2) ** 2
    val = lambda n, m: -2 * s2 * (1 - float(np.dot(n, m)))
    rhs = 0.0
    for x in r:
        for w in r:
            for z in r:
                for y in r:
                    if x == z or y == w:
                        continue
                    if adj[y, z] and adj[w, x] and dd(x, y) and dd(z, w):
                        rhs += val(des_axis(x, y), des_axis(z, w))
                    elif adj[x, y] and adj[z, w] and dd(y, z) and dd(w, x):
                        rhs += val(des_axis(y, z), des_axis(w, x))
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))
