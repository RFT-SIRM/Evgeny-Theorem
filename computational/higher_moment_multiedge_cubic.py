"""Exact finite checks for the cubic trace of the oriented face-side operator.

Uses only the Python standard library. The graph-cycle enumeration is
O(sum_v degree(v)^2), not O(number_of_vertices^3). The matrix arithmetic
uses Gaussian rationals, so the cubic trace identity is checked exactly.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations


Gaussian = tuple[Fraction, Fraction]
Matrix2 = tuple[tuple[Gaussian, Gaussian], tuple[Gaussian, Gaussian]]
Point = tuple[int, int]
Edge = tuple[Point, Point]

_ZERO: Gaussian = (Fraction(0), Fraction(0))
_ONE: Gaussian = (Fraction(1), Fraction(0))
_IDENTITY: Matrix2 = ((_ONE, _ZERO), (_ZERO, _ONE))


def _gadd(a: Gaussian, b: Gaussian) -> Gaussian:
    return (a[0] + b[0], a[1] + b[1])


def _gneg(a: Gaussian) -> Gaussian:
    return (-a[0], -a[1])


def _gmul(a: Gaussian, b: Gaussian) -> Gaussian:
    return (
        a[0] * b[0] - a[1] * b[1],
        a[0] * b[1] + a[1] * b[0],
    )


def _gconj(a: Gaussian) -> Gaussian:
    return (a[0], -a[1])


def _gscale(k: int, a: Gaussian) -> Gaussian:
    return (k * a[0], k * a[1])


def _mneg(a: Matrix2) -> Matrix2:
    return tuple(tuple(_gneg(a[i][j]) for j in range(2)) for i in range(2))


def _mmul(a: Matrix2, b: Matrix2) -> Matrix2:
    return tuple(
        tuple(
            _gadd(
                _gmul(a[i][0], b[0][j]),
                _gmul(a[i][1], b[1][j]),
            )
            for j in range(2)
        )
        for i in range(2)
    )


def _mdagger(a: Matrix2) -> Matrix2:
    return tuple(
        tuple(_gconj(a[j][i]) for j in range(2))
        for i in range(2)
    )


def _mtrace(a: Matrix2) -> Gaussian:
    return _gadd(a[0][0], a[1][1])


def _su2_quaternion(q: tuple[Fraction, Fraction, Fraction, Fraction]) -> Matrix2:
    """SU(2) matrix [[w+iz, y+ix],[-y+ix,w-iz]]."""
    w, x, y, z = (Fraction(v) for v in q)
    alpha = (w, z)
    beta = (y, x)
    return (
        (alpha, beta),
        (_gneg(_gconj(beta)), _gconj(alpha)),
    )


_TEST_ROTATIONS = (
    _su2_quaternion((Fraction(3, 5), Fraction(4, 5), 0, 0)),
    _su2_quaternion((Fraction(5, 13), 0, Fraction(12, 13), 0)),
    _su2_quaternion((Fraction(3, 5), 0, 0, Fraction(4, 5))),
)


def faces_exact(m: int) -> list[tuple[Point, Point, Point]]:
    if m < 0:
        raise ValueError("level must be nonnegative")
    faces = [((0, 0), (1, 0), (0, 1))]
    for k in range(m):
        shift = 2**k
        previous = faces
        faces = [
            tuple((x + dx, y + dy) for x, y in face)
            for dx, dy in ((0, 0), (shift, 0), (0, shift))
            for face in previous
        ]
    return faces


def oriented_triangle_inventory(m: int):
    """Return all oriented graph 3-cycles with their edge occurrence IDs."""
    faces = faces_exact(m)
    directed: dict[Edge, int] = {}
    adjacency: dict[Point, set[Point]] = defaultdict(set)

    for face_index, face in enumerate(faces):
        sides = (
            (face[0], face[1]),
            (face[1], face[2]),
            (face[2], face[0]),
        )
        for side_index, edge in enumerate(sides):
            assert edge not in directed
            assert (edge[1], edge[0]) not in directed
            directed[edge] = 3 * face_index + side_index
            adjacency[edge[0]].add(edge[1])
            adjacency[edge[1]].add(edge[0])

    triangles: set[tuple[Point, Point, Point]] = set()
    for a, neighbors in adjacency.items():
        for b, c in combinations(sorted(neighbors), 2):
            if c in adjacency[b]:
                triangles.add(tuple(sorted((a, b, c))))

    upward = {frozenset(face) for face in faces}
    cycles = []
    for a, b, c in sorted(triangles):
        forward = ((a, b), (b, c), (c, a))
        reverse = ((a, c), (c, b), (b, a))
        valid = [
            edges
            for edges in (forward, reverse)
            if all(edge in directed for edge in edges)
        ]
        assert len(valid) == 1, (m, (a, b, c), valid)

        edges = valid[0]
        occurrence_ids = tuple(directed[edge] for edge in edges)
        assert len(set(occurrence_ids)) == 3

        vertices = frozenset((a, b, c))
        cycles.append({
            "vertices": vertices,
            "edges": edges,
            "occurrence_ids": occurrence_ids,
            "kind": "up" if vertices in upward else "down",
        })

    downward_found = {
        cycle["vertices"]
        for cycle in cycles
        if cycle["kind"] == "down"
    }

    downward_expected = set()
    faces_by_base = {face[0]: face for face in faces}
    for parent in faces_exact(m - 1) if m else []:
        x, y = parent[0]
        face_a = faces_by_base[(2 * x, 2 * y)]
        face_b = faces_by_base[(2 * x + 1, 2 * y)]
        face_c = faces_by_base[(2 * x, 2 * y + 1)]

        downward_edges = (
            (face_c[0], face_c[1]),
            (face_b[2], face_b[0]),
            (face_a[1], face_a[2]),
        )
        assert all(edge in directed for edge in downward_edges)

        downward_vertices = frozenset((
            face_c[0],
            face_c[1],
            face_b[0],
        ))
        downward_expected.add(downward_vertices)

    assert downward_found == downward_expected
    assert len(faces) == 3**m
    assert len(directed) == 3 * 3**m
    assert len([c for c in cycles if c["kind"] == "up"]) == 3**m
    assert len(downward_found) == (3**(m - 1) if m else 0)
    assert len(cycles) == (4 * 3**(m - 1) if m else 1)
    assert len(cycles) == len(upward) + len(downward_found)

    return faces, directed, adjacency, cycles


def exact_cubic_trace_check(m: int) -> Gaussian:
    """Check Tr(A^3) = -6 sum_cycles Re tr(U1 U2 U3), exactly."""
    faces, directed, adjacency, cycles = oriented_triangle_inventory(m)

    rotations: dict[int, Matrix2] = {}
    blocks: dict[tuple[Point, Point], Matrix2] = {}

    for face_index, face in enumerate(faces):
        sides = (
            (face[0], face[1]),
            (face[1], face[2]),
            (face[2], face[0]),
        )
        for side_index, (tail, head) in enumerate(sides):
            occurrence_id = 3 * face_index + side_index
            unitary = _TEST_ROTATIONS[occurrence_id % 3]
            assert _mmul(_mdagger(unitary), unitary) == _IDENTITY
            rotations[occurrence_id] = unitary
            blocks[(tail, head)] = _mneg(unitary)
            blocks[(head, tail)] = _mneg(_mdagger(unitary))

    # Direct trace of A^3, summed over closed walks of length three.
    direct = _ZERO
    for p, neighbors in adjacency.items():
        for q in neighbors:
            for r in adjacency[q]:
                if p in adjacency[r]:
                    product = _mmul(
                        _mmul(blocks[(p, q)], blocks[(q, r)]),
                        blocks[(r, p)],
                    )
                    direct = _gadd(direct, _mtrace(product))

    # Cycle formula. SU(2) products have real trace.
    by_cycles = _ZERO
    for cycle in cycles:
        u1, u2, u3 = (
            rotations[i] for i in cycle["occurrence_ids"]
        )
        product_trace = _mtrace(_mmul(_mmul(u1, u2), u3))
        assert product_trace[1] == 0, product_trace
        by_cycles = _gadd(by_cycles, _gscale(-6, product_trace))

    assert direct == by_cycles, (m, direct, by_cycles)
    return direct


def _format_gaussian(value: Gaussian) -> str:
    real, imag = value
    if imag == 0:
        return str(real)
    return f"({real}) + ({imag})i"


def main() -> None:
    for m in range(1, 9):
        faces, directed, _, cycles = oriented_triangle_inventory(m)
        upward = sum(c["kind"] == "up" for c in cycles)
        downward = sum(c["kind"] == "down" for c in cycles)
        print(
            f"cycle census m={m}: blocks={len(directed)}, "
            f"up={upward}, down={downward}, total={len(cycles)}"
        )

    for m in range(1, 4):
        value = exact_cubic_trace_check(m)
        print(f"exact Tr(A^3) check m={m}: {_format_gaussian(value)}")

    print("All exact multiedge cubic checks passed.")


if __name__ == "__main__":
    main()
