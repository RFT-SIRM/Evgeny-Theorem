import itertools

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


def _src(i):
    if i == 0:
        return ("v", 0)
    if i == 1:
        return ("m", 0, 1)
    return ("m", 0, i)


def _tgt(i):
    if i == 0:
        return ("m", 0, 1)
    if i == 1:
        return ("v", 1)
    return ("m", 1, i)


def _tr(i, e):
    return (_tgt(i), _src(i)) if e else (_src(i), _tgt(i))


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


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5, 6])
def test_closing_table(d):
    n = d + 1
    for i, j in itertools.product(range(n), repeat=2):
        for e, f in itertools.product([False, True], repeat=2):
            x, y = _tr(i, e)
            z, w = _tr(j, f)
            closes = _adj(y, z) and _adj(w, x) and x != z and y != w
            expected = i != j and not ({i, j} == {0, 1}) and e != f
            assert closes == expected


@pytest.mark.parametrize("d", [1, 2, 3, 4, 5, 6])
def test_traversals_are_the_designated_edges_and_distinct(d):
    n = d + 1
    verts = [("v", i) for i in range(n)] + [("m", i, j) for i in range(n) for j in range(i + 1, n)]
    trav = {}
    for i in range(n):
        for e in (False, True):
            assert _tr(i, e) not in trav
            trav[_tr(i, e)] = (i, e)
    dd = {(x, y) for x in verts for y in verts if _des(x, y) or _des(y, x)}
    assert dd == set(trav)
    for i in range(n):
        assert _des(_src(i), _tgt(i))
        assert _cell_idx(_src(i), _tgt(i)) == i
