import pytest

from graph.sg_simplex_graph import sg_simplex_graph_with_cells


def _ind(i, k):
    return 1 if k == i else 0


def _pos(digits, n):
    """posFn of SimplexCoords.lean: sum of 2^t e_{digits[t]}, least significant digit first."""
    out = [0] * n
    for t, a in enumerate(digits):
        out[a] += 2 ** t
    return out


def _vec_of(u, n):
    if u[0] == "v":
        return [2 * _ind(u[1], k) for k in range(n)]
    return [_ind(u[1], k) + _ind(u[2], k) for k in range(n)]


def _phi(digits, u, n):
    p = _pos(digits, n)
    v = _vec_of(u, n)
    return tuple(2 * p[k] + v[k] for k in range(n))


def _block_vertices(n):
    return [("v", i) for i in range(n)] + [("m", i, j) for i in range(n) for j in range(i + 1, n)]


@pytest.mark.parametrize("d,m", [(1, 3), (2, 1), (2, 2), (2, 3), (3, 2), (3, 3), (4, 2)])
def test_coordinate_model_is_the_graph_of_the_repository(d, m):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    n = d + 1
    K = m - 1
    blocks = len(cells) // n
    assert blocks == n ** K
    for b in range(blocks):
        digits = [(b // n ** t) % n for t in range(K)]
        block_cells = cells[n * b:n * b + n]
        # the vertices of the block are the images of the vertices of the standard block
        expected = {_phi(digits, u, n) for u in _block_vertices(n)}
        assert {V[v] for v in {x for cell in block_cells for x in cell}} == expected
        # cell i of the block is the set of images of the vertices v_i, m_ij
        for i, cell in enumerate(block_cells):
            cell_expected = [
                _phi(digits, ("v", i) if j == i else ("m", min(i, j), max(i, j)), n)
                for j in range(n)
            ]
            assert [V[v] for v in cell] == cell_expected


@pytest.mark.parametrize("n,K", [(3, 2), (3, 3), (4, 2), (2, 4)])
def test_the_address_is_determined_by_the_position(n, K):
    import itertools
    seen = {}
    for w in itertools.product(range(n), repeat=K):
        key = tuple(_pos(list(w), n))
        assert key not in seen
        seen[key] = w
