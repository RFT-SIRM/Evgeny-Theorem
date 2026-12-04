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


@pytest.mark.parametrize("d", [2, 3, 4, 5, 6])
def test_general_weights_specialise_to_the_block_law(d):
    from computational import sg_simplex_h6_block_law as bl

    for typ, (p0, p1) in {"I": (0, 0), "E0": (0, d), "E1": (d, 0), "G": (d, d)}.items():
        assert cm.weights_pp(d, p0, p1) == bl.weights(d, typ)


@pytest.mark.parametrize(
    "d,p0,p1", [(2, 1, 0), (2, 3, 1), (3, 2, 1), (3, 0, 3), (3, 4, 2), (4, 2, 3), (4, 0, 5)]
)
def test_weights_for_arbitrary_numbers_of_pendant_neighbours(d, p0, p1):
    assert cm.certify_pp(d, p0, p1, 1) == 13


def test_the_degree_of_the_pendant_neighbours_does_not_matter():
    for q in (1, 2, 5, 9):
        assert cm.certify_pp(3, 2, 1, q) == 13


def test_general_weights_detect_a_wrong_coefficient(monkeypatch):
    original = cm.weights_pp

    def altered(d, p0, p1):
        w0, w1, w3 = original(d, p0, p1)
        w3 = {k: v + 1 for k, v in w3.items()}
        return w0, w1, w3

    monkeypatch.setattr(cm, "weights_pp", altered)
    with pytest.raises(AssertionError):
        cm.certify_pp(2, 1, 1, 1)
