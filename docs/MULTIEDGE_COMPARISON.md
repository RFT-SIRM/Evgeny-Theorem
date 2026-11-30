# Multiedge model versus the existing one-flux-edge theorems

This note records how the multiedge results of PR #31 relate to the existing
H⁴/H⁶/H⁸ theorems, so that the two operator conventions are not conflated. Nothing
here is a Lean-kernel statement; the status of each claim is given explicitly.

## Two different operators

| | one-flux-edge, **index** orientation | one-flux-edge, **geometric** orientation | multiedge |
|---|---|---|---|
| flux sides per face | 1 | 1 | 3 (all directed sides) |
| side direction | by vertex index (`a, b = sorted(e)`) | always `face[0] → face[1]` | `a→b`, `b→c`, `c→a` of the face |
| angles | one angle θ | one angle θ | θ₁, θ₂, θ₃ |
| used by | `src/operators`, `docs/HIGHER_MOMENTS.md`, `traceDefect_closed` | `docs/ORIENTATION_NOTE.md` ("geometric") | `GeneralAxesMultiedge.lean`, `computational/multiedge_p*_exact_certificate.py` |

Axes are X, Y, Z by face index modulo 3 and the control uses the Z axis on every
face, in all three columns.

## What reduces to what

* The multiedge operator at angles **(θ, 0, 0)** is exactly the one-flux-edge
  operator in the **geometric** orientation: the other two sides carry the identity.
  It is **not** the index-orientation operator.
* The two one-flux-edge operators differ by reversing the flux edge of the faces with
  `face[0] > face[1]`. The number of such faces is `(3^(m-1) - 1)/2` (checked for
  m = 1…7 by `tests/test_multiedge_single_edge_closed_forms.py`; this count is a
  finite check, not a proved formula).
* For p = 4 the defects differ by exactly `32 s² · N_flip(m)`, which explains
  `-16(3^(m-1)+1)` versus `-32·3^(m-1)`. For p = 6 and p = 8 no such simple relation
  holds; the two families are genuinely different functions (table below).

## Closed forms in the geometric orientation, c = cos(θ/2), s = sin(θ/2)

Specialisations to (θ, 0, 0) of the multiedge Fourier tables. Re-checked exactly at
rational points on the circle by `computational/multiedge_single_edge_closed_forms.py`.

* p = 4, m ≥ 1: `Δ = -32·3^(m-1)·s²`
* p = 6, m ≥ 2: `Δ = 3^(m-2)·A₆ + B₆`, `A₆ = -1440 s³ + s²(1440 c - 24528)`,
  `B₆ = 96 s³ + s²(1824 - 96 c)`
* p = 8, m ≥ 2: `Δ = 3^(m-2)·A₈ + B₈`,
  `A₈ = 1440 s⁴ + s³(1472 c - 251776) + s²(305536 c - 2408448)`,
  `B₈ = -160 s⁴ + s³(41728 - 128 c) + s²(304064 - 47104 c)`

Status: exact checks at levels m = 2…5 (p = 4: m = 1…4 in the test suite); no Lean
theorem and no proof for all m.

## Side by side at θ = π (s = 1, c = 0)

| p | m | index orientation (existing theorem) | geometric orientation (this note) | difference |
|---|---|---:|---:|---:|
| 4 | 2 | -64 | -96 | -32 |
| 4 | 3 | -160 | -288 | -128 |
| 4 | 4 | -448 | -864 | -416 |
| 6 | 2 | -14976 | -24048 | -9072 |
| 6 | 3 | -39648 | -75984 | -36336 |
| 6 | 4 | -113664 | -231792 | -118128 |
| 8 | 2 | -1373696 | -2313152 | -939456 |
| 8 | 3 | -3843584 | -7630720 | -3787136 |
| 8 | 4 | -11253248 | -23583424 | -12330176 |

The index-orientation columns are the existing theorems of `docs/HIGHER_MOMENTS.md`
(H⁶ and H⁸ via the all-angle formulas for m ≥ 2). They were also checked against
`src/operators` for m = 2, 3, 4 when this note was written.

## Multiedge general angles

`computational/multiedge_p4_exact_certificate.py` (m = 1…4),
`multiedge_p6_exact_certificate.py` (m = 2…4 on the full grid, m = 5 spot checks) and
`multiedge_p8_exact_certificate.py` (m = 2, 3 on the full grid, m = 4, 5 spot checks)
certify, in exact arithmetic on a product grid that determines the trigonometric
polynomial, that for m ≥ 2 (m ≥ 1 for p = 4) the defect is an affine function of
`3^m` with rational Fourier coefficients in (θ₁/2, θ₂/2, θ₃/2). Level m = 1 does not
obey the same law for p = 6 and p = 8.

For p = 4, with Θ = θ₁+θ₂+θ₃ and ψ over `(θᵢ+θⱼ−θₖ)/2`,
`Δ₄ = 3^(m-1)·[ -36 + 8Σ(cos θⱼ - sin θⱼ) + 4Σ_{j<k}(cos(θⱼ+θₖ) + sin(θⱼ+θₖ))
+ 144 cos(Θ/2) + 48 sin(Θ/2) - 48Σ_ψ(cos ψ + sin ψ) ]`.

## What is not claimed

* No statement for all m is proved here; all of the above are exact finite checks.
* The H¹² theorem is not compared in this note.
* The multiedge Lean development (`GeneralAxesMultiedge.lean`) is not touched.
