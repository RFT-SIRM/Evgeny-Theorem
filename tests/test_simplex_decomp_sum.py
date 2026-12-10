import numpy as np
import pytest

from graph.sg_simplex_graph import sg_simplex_graph_with_cells


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (3, 2), (1, 3)])
def test_sum_over_closed_walks_is_the_sum_over_blocks(d, m):
    V, E, cells = sg_simplex_graph_with_cells(d, m)
    n = d + 1
    rng = np.random.default_rng(10 * d + m)
    adj = {v: set() for v in range(len(V))}
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)
    blocks = [
        sorted({v for cell in cells[n * b:n * b + n] for v in cell})
        for b in range(len(cells) // n)
    ]
    weights = {}

    def f(x, y, z, w):
        if x == z or y == w:
            return 0.0
        if not (y in adj[x] and z in adj[y] and w in adj[z] and x in adj[w]):
            return 0.0
        return weights.setdefault((x, y, z, w), float(rng.normal()))

    total = sum(f(x, y, z, w) for x in adj for y in adj[x] for z in adj[y] for w in adj[z])
    by_block = sum(
        f(x, y, z, w) for block in blocks for x in block for y in block for z in block for w in block
    )
    assert abs(total - by_block) < 1e-9
    # each walk with non-zero weight lies in exactly one block
    membership = [set(block) for block in blocks]
    for (x, y, z, w) in weights:
        assert sum(1 for b in membership if {x, y, z, w} <= b) == 1
