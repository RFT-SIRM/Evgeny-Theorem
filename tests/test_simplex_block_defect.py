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


def _adj(x, y):
    if x[0] == "v" and y[0] == "v":
        return False
    if x[0] == "v":
        return x[1] in (y[1], y[2])
    if y[0] == "v":
        return y[1] in (x[1], x[2])
    a, b, c, e = x[1], x[2], y[1], y[2]
    return (not (a == c and b == e)) and (a == c or a == e or b == c or b == e)


def _src(i):
    return ("v", 0) if i == 0 else ("m", 0, 1) if i == 1 else ("m", 0, i)


def _tgt(i):
    return ("m", 0, 1) if i == 0 else ("v", 1) if i == 1 else ("m", 1, i)


@pytest.mark.parametrize("d,seed", [(1, 0), (2, 1), (3, 2), (4, 3)])
def test_block_defect_formula(d, seed):
    n = d + 1
    rng = np.random.default_rng(seed)
    theta = 1.3
    verts = [("v", i) for i in range(n)] + [("m", i, j) for i in range(n) for j in range(i + 1, n)]
    index = {v: k for k, v in enumerate(verts)}
    cell_axis = [_axis(rng) for _ in range(n)]
    cax = _axis(rng)
    directed = {(_src(i), _tgt(i)): i for i in range(n)}

    def block(x, y, rot):
        if (x, y) in directed:
            return rot(directed[(x, y)])
        if (y, x) in directed:
            return rot(directed[(y, x)]).conj().T
        return np.eye(2, dtype=complex) if _adj(x, y) else np.zeros((2, 2), dtype=complex)

    def tr4(rot, rep):
        size = 2 * len(verts)
        a = np.zeros((size, size), dtype=complex)
        for x in verts:
            for y in verts:
                a[2 * index[x]:2 * index[x] + 2, 2 * index[y]:2 * index[y] + 2] = block(x, y, rot)
        h = np.diag(rep) - a
        return np.einsum("ij,jk,kl,li->", h, h, h, h)

    dvec = rng.normal(size=len(verts)) + 1j * rng.normal(size=len(verts))
    rep = np.repeat(dvec, 2)
    lhs = tr4(lambda i: _rotation(cell_axis[i], theta), rep) - tr4(
        lambda i: _rotation(cax, theta), rep
    )
    s2 = np.sin(theta / 2) ** 2
    rhs = 4 * sum(
        -2 * s2 * (1 - float(np.dot(cell_axis[i], cell_axis[j])))
        for i in range(n)
        for j in range(n)
        if i != j and not ((i == 0 and j == 1) or (i == 1 and j == 0))
    )
    assert abs(lhs - rhs) < 1e-8 * max(1.0, abs(lhs))
