from computational.sg_simplex_h4_exact_certificate import n_diff


def pair_count(n):
    return sum(
        1
        for i in range(n)
        for j in range(n)
        if i % 3 != j % 3 and not ((i == 0 and j == 1) or (i == 1 and j == 0))
    )


def test_pair_count_is_twice_n_diff_minus_one():
    for d in range(1, 120):
        assert pair_count(d + 1) == 2 * (n_diff(d) - 1)


def test_pair_count_closed_form():
    for n in range(2, 200):
        residues = [sum(1 for k in range(n) if k % 3 == a) for a in range(3)]
        assert pair_count(n) == n * n - sum(c * c for c in residues) - 2
