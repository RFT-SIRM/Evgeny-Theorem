import itertools

import pytest


def _block(d):
    """The block of SG_d(1) as a union of d+1 cliques (cell i = {v_i} + {m_ij : j != i})."""
    n = d + 1
    corner = {i: ("v", i) for i in range(n)}
    mid = lambda i, j: ("m", min(i, j), max(i, j))
    cells = {i: [corner[i]] + [mid(i, j) for j in range(n) if j != i] for i in range(n)}
    edges = set()
    for cell in cells.values():
        for a, b in itertools.combinations(cell, 2):
            edges.add(frozenset((a, b)))
    return n, edges, corner, mid, cells


def _lean_adj(x, y):
    """The adjacency of `SimplexBlock.adj`."""
    if x[0] == "v" and y[0] == "v":
        return False
    if x[0] == "v" and y[0] == "m":
        return x[1] in (y[1], y[2])
    if x[0] == "m" and y[0] == "v":
        return y[1] in (x[1], x[2])
    a, b, c, e = x[1], x[2], y[1], y[2]
    return (not (a == c and b == e)) and (a == c or a == e or b == c or b == e)


def _lean_des(x, y):
    """The designated directed edges of `SimplexBlock.des`."""
    if x[0] == "v" and y[0] == "m":
        return x[1] == 0 and y[1] == 0 and y[2] == 1
    if x[0] == "m" and y[0] == "v":
        return x[1] == 0 and x[2] == 1 and y[1] == 1
    if x[0] == "m" and y[0] == "m":
        return x[1] == 0 and y[1] == 1 and x[2] == y[2] and x[2] >= 2
    return False


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5, 6])
def test_lean_adjacency_is_the_union_of_cell_cliques(d):
    n, edges, corner, mid, cells = _block(d)
    verts = [corner[i] for i in range(n)] + [mid(i, j) for i in range(n) for j in range(i + 1, n)]
    for x in verts:
        for y in verts:
            assert _lean_adj(x, y) == (frozenset((x, y)) in edges and x != y)


@pytest.mark.parametrize("d", [2, 3, 4, 5, 6])
def test_designated_edges_are_one_per_cell_inside_the_cell(d):
    n, edges, corner, mid, cells = _block(d)
    verts = [corner[i] for i in range(n)] + [mid(i, j) for i in range(n) for j in range(i + 1, n)]
    des = [(x, y) for x in verts for y in verts if _lean_des(x, y)]
    assert len(des) == n
    expected = [(corner[0], mid(0, 1)), (mid(0, 1), corner[1])] + [
        (mid(0, i), mid(1, i)) for i in range(2, n)
    ]
    assert sorted(des) == sorted(expected)
    for i, (x, y) in enumerate(expected):
        assert x in cells[i] and y in cells[i]
        assert frozenset((x, y)) in edges


@pytest.mark.parametrize("d", [2, 3, 4, 5])
def test_conditions_htri_hq_horient(d):
    n, edges, corner, mid, cells = _block(d)
    verts = [corner[i] for i in range(n)] + [mid(i, j) for i in range(n) for j in range(i + 1, n)]
    dd = lambda x, y: _lean_des(x, y) or _lean_des(y, x)
    adj = _lean_adj
    for x, y, z in itertools.product(verts, repeat=3):
        if adj(x, y) and adj(y, z) and adj(z, x):
            assert not ((dd(x, y) and dd(y, z)) or (dd(y, z) and dd(z, x)) or (dd(z, x) and dd(x, y)))
    for x, y, z, w in itertools.product(verts, repeat=4):
        if x == z or y == w or not (adj(x, y) and adj(y, z) and adj(z, w) and adj(w, x)):
            continue
        assert not (dd(x, y) and dd(y, z)) and not (dd(y, z) and dd(z, w))
        assert not (dd(z, w) and dd(w, x)) and not (dd(w, x) and dd(x, y))
        if dd(x, y) and dd(z, w):
            assert (_lean_des(x, y) and _lean_des(w, z)) or (_lean_des(y, x) and _lean_des(z, w))
