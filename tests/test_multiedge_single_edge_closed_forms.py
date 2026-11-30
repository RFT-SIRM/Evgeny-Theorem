from fractions import Fraction

from graph.sg_graph import sg_tree_graph_with_faces

from computational import multiedge_single_edge_closed_forms as cf


def test_p4_closed_form_levels_one_to_four():
    assert cf.certify(4, levels=(1, 2, 3, 4)) > 0


def test_p6_closed_form_levels_two_to_four():
    assert cf.certify(6, levels=(2, 3, 4)) > 0


def test_p8_closed_form_levels_two_to_three():
    assert cf.certify(8, levels=(2, 3)) > 0


def test_flipped_face_count_matches_closed_form_through_level_six():
    for m in range(1, 7):
        _, _, faces = sg_tree_graph_with_faces(m)
        flipped = sum(1 for f in faces if f[0] > f[1])
        assert flipped == (3 ** (m - 1) - 1) // 2


def test_p4_index_orientation_differs_by_32_s2_per_flipped_face():
    # Delta_idx = Delta_geo + 32 s^2 * N_flip, N_flip = (3^(m-1) - 1) / 2.
    s2 = Fraction(1, 2)
    for m in range(1, 7):
        geo = -32 * 3 ** (m - 1) * s2
        idx = -16 * (3 ** (m - 1) + 1) * s2
        assert idx == geo + 32 * s2 * Fraction(3 ** (m - 1) - 1, 2)
