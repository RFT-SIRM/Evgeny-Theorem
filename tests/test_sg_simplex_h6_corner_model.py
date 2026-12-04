import pytest

from computational import sg_simplex_h6_corner_model as cm
from computational.sg_simplex_h4_general_axes import AXIS_POOL


def shifted(a, b):
    return lambda k: AXIS_POOL[(a * k + b) % len(AXIS_POOL)]


@pytest.mark.parametrize("d", [2, 3])
@pytest.mark.parametrize("typ", ["I", "E0", "E1", "G"])
def test_glued_corners_are_pendant_neighbours(d, typ):
    assert cm.certify(d, typ) == 13


@pytest.mark.parametrize("d,typ", [(4, "G"), (4, "E0"), (5, "I")])
def test_higher_dimensions(d, typ):
    assert cm.certify(d, typ) == 13


@pytest.mark.parametrize("a,b", [(3, 1), (9, 5), (4, 2)])
def test_other_axis_assignments(a, b):
    assert cm.certify(3, "G", shifted(a, b)) == 13


def test_a_wrong_weight_is_detected(monkeypatch):
    original = cm.weights

    def altered(d, typ):
        w0, w1, w3 = original(d, typ)
        if (d, typ) == (3, "G"):
            w0 = dict(w0)
            w0[(0, 2)] += 1
        return w0, w1, w3

    monkeypatch.setattr(cm, "weights", altered)
    with pytest.raises(AssertionError):
        cm.certify(3, "G")


def test_pendant_vertices_raise_the_degree_of_the_corner_to_2d():
    # d pendant vertices per glued corner: corner degree d + d = 2d.
    from graph.sg_simplex_graph import sg_simplex_graph_with_cells

    d = 3
    verts, edges, cells = sg_simplex_graph_with_cells(d, 1)
    v0, v1 = cm._corners(cells, d + 1)
    deg = {v: sum(1 for e in edges if v in e) for v in (v0, v1)}
    assert deg == {v0: d, v1: d}
    assert all(deg[v] + d == 2 * d for v in (v0, v1))
