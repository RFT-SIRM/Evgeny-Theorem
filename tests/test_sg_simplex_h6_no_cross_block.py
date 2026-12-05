from math import comb

import numpy as np
import pytest

from computational import sg_simplex_h6_no_cross_block as nb


@pytest.mark.parametrize("d,m", [(2, 1), (2, 2), (2, 3), (3, 2)])
def test_closed_six_walks_have_the_expected_structure(d, m):
    stats = nb.check(d, m)
    r = d + 1
    holes = r ** (m - 2) * comb(r, 3) if m >= 2 else 0
    # a hexagon gives 6 starting points times 2 directions
    assert stats["hole_hexagons"] == 12 * holes
    if m == 1:
        assert stats["cross_walks"] == 0


@pytest.mark.parametrize("d,m", [(2, 2), (2, 3), (3, 2)])
def test_every_pair_of_triangles_in_different_blocks_carries_all_orientations(d, m):
    combos = nb.orientation_combinations(d, m)
    assert combos
    assert all(len(v) == 4 for v in combos.values())


def _su2(rng):
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    a, b, c, e = q
    return np.array([[a + 1j * b, c + 1j * e], [-c + 1j * e, a - 1j * b]])


def test_su2_trace_identity_and_orientation_sum():
    rng = np.random.default_rng(0)
    for _ in range(50):
        x, y = _su2(rng), _su2(rng)
        inv = lambda u: u.conj().T
        tr = np.trace
        assert abs(tr(x @ y) + tr(x @ inv(y)) - tr(x) * tr(y)) < 1e-12
        total = sum(tr(xe @ ye).real for xe in (x, inv(x)) for ye in (y, inv(y)))
        assert abs(total - 2 * tr(x).real * tr(y).real) < 1e-12
