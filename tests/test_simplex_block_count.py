import itertools

import numpy as np
import pytest


def _adj(x, y):
    if x[0] == "v" and y[0] == "v":
        return False
    if x[0] == "v":
        return x[1] in (y[1], y[2])
    if y[0] == "v":
        return y[1] in (x[1], x[2])
    a, b, c, e = x[1], x[2], y[1], y[2]
    return (not (a == c and b == e)) and (a == c or a == e or b == c or b == e)


def _des(x, y):
    if x[0] == "v" and y[0] == "m":
        return x[1] == 0 and y[1] == 0 and y[2] == 1
    if x[0] == "m" and y[0] == "v":
        return x[1] == 0 and x[2] == 1 and y[1] == 1
    if x[0] == "m" and y[0] == "m":
        return x[1] == 0 and y[1] == 1 and x[2] == y[2] and x[2] >= 2
    return False


def _cell_idx(x, y):
    if x[0] == "v" and y[0] == "m":
        return 0
    if x[0] == "m" and y[0] == "v":
        return 1
    if x[0] == "m" and y[0] == "m":
        return x[2]
    return 0


def _vertices(n):
    return [("v", i) for i in range(n)] + [("m", i, j) for i in range(n) for j in range(i + 1, n)]


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5])
def test_closed_walks_collapse_to_pairs_of_cells(d):
    n = d + 1
    rng = np.random.default_rng(d)
    table = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    verts = _vertices(n)
    dd = lambda x, y: _des(x, y) or _des(y, x)
    cell = lambda x, y: _cell_idx(x, y) if _des(x, y) else _cell_idx(y, x)
    total = 0
    for x, y in itertools.product(verts, repeat=2):
        if not dd(x, y):
            continue
        for z, w in itertools.product(verts, repeat=2):
            if not dd(z, w):
                continue
            if _adj(y, z) and _adj(w, x) and x != z and y != w:
                total += table[cell(x, y), cell(z, w)]
    expected = 2 * sum(
        table[i, j]
        for i in range(n)
        for j in range(n)
        if i != j and not ((i == 0 and j == 1) or (i == 1 and j == 0))
    )
    assert abs(total - expected) < 1e-9
