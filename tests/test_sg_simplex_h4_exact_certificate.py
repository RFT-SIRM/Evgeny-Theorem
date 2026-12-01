from fractions import Fraction

import pytest

from computational import sg_simplex_h4_exact_certificate as cert


@pytest.mark.parametrize("d,m", [(1, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 2), (5, 1), (6, 1)])
def test_one_flux_edge_closed_form(d, m):
    assert cert.certify(d, m, "one") == 9


@pytest.mark.parametrize("d,m", [(2, 3), (3, 2), (3, 3), (4, 2)])
def test_all_edges_closed_form(d, m):
    assert cert.certify(d, m, "all") == 9


def test_n_diff_values_and_constants():
    # c_d = 16 (N_diff - 1): 0, 32, 64, 112, 176, 240, 320, 416, 512 for d = 1..9
    expected = [0, 32, 64, 112, 176, 240, 320, 416, 512]
    assert [16 * (cert.n_diff(d) - 1) for d in range(1, 10)] == expected


def test_dimension_two_matches_geometric_orientation_theorem():
    # docs/ORIENTATION_NOTE.md: geometric orientation gives -32 * 3**(m-1) * s^2
    for m in (1, 2, 3):
        for node in cert.NODES:
            _, s = cert._cs(node)
            assert cert.exact_defect(2, m, "one", node) == -32 * 3 ** (m - 1) * s * s


def test_tetrahedron_one_edge_defect_is_minus_16_times_4_to_m_s_squared():
    node = (1, 2)
    _, s = cert._cs(node)
    for m in (1, 2, 3):
        assert cert.exact_defect(3, m, "one", node) == Fraction(-16 * 4**m) * s * s


def test_certificate_detects_a_wrong_table_entry(monkeypatch):
    a, b = cert.ALL_TABLES[3]
    monkeypatch.setitem(cert.ALL_TABLES, 3, ((a[0] + 1,) + a[1:], b))
    with pytest.raises(AssertionError):
        cert.certify(3, 1, "all")
