<div align="center">

# Evgeny's Theorem

### Spectral trace identities for non-commutative SU(2) operators on the Sierpiński gasket

<p align="center">
  <sub>CORE MATHEMATICAL RESULTS</sub>
</p>
<p align="center">
  <a href="THEOREM.md"><img src="docs/badges/h4-gasket.svg" width="168" height="34" alt="Fourth-moment theorem for every level and angle"></a>&nbsp;&nbsp;
  <a href="docs/SG_SIMPLEX_H4_PROOF.md"><img src="docs/badges/h4-simplex.svg" width="168" height="34" alt="Fourth-moment theorem for all simplex dimensions and levels"></a>&nbsp;&nbsp;
  <a href="THEOREM.md#normalized-invariant"><img src="docs/badges/normalized-limit.svg" width="168" height="34" alt="Exact normalized invariant limit, minus eight ninths at pi over two"></a>&nbsp;&nbsp;
  <a href="docs/PROOF.md"><img src="docs/badges/su2-operator.svg" width="168" height="34" alt="Non-commutative SU2 connection operator model"></a>
</p>

<p align="center">
  <sub>LEAN-FORMALIZED RESULTS</sub>
</p>
<p align="center">
  <a href="formalization/README.md"><img src="docs/badges/lean-h4.svg" width="168" height="34" alt="Lean formalization of the fourth-moment closed form"></a>&nbsp;&nbsp;
  <a href="formalization/EvgenyTheorem/SimplexArithmetic.lean"><img src="docs/badges/lean-simplex.svg" width="168" height="34" alt="Lean formalization of the simplex fourth-moment theorem"></a>&nbsp;&nbsp;
  <a href="docs/HIGHER_MOMENTS.md"><img src="docs/badges/h10-affine.svg" width="168" height="34" alt="Lean affine tenth-moment result for levels at least five"></a>&nbsp;&nbsp;
  <a href="docs/HIGHER_MOMENTS.md"><img src="docs/badges/h12-affine.svg" width="168" height="34" alt="Lean affine twelfth-moment result for levels at least three"></a>
</p>

<p align="center">
  <sub>HIGHER MOMENTS &amp; REPRODUCIBILITY</sub>
</p>
<p align="center">
  <a href="docs/HIGHER_MOMENTS.md"><img src="docs/badges/h6-h8-recurrence.svg" width="168" height="34" alt="Lean recurrences for sixth and eighth moments, levels at least three"></a>&nbsp;&nbsp;
  <a href="docs/HIGHER_MOMENTS.md"><img src="docs/badges/higher-moment-certificates.svg" width="168" height="34" alt="Exact finite certificates for higher-moment bridges"></a>&nbsp;&nbsp;
  <a href="VERIFICATION.md"><img src="docs/badges/python-verification.svg" width="168" height="34" alt="Python regression and reproducibility record"></a>&nbsp;&nbsp;
  <a href="LICENSE"><img src="docs/badges/license.svg" width="168" height="34" alt="Apache License 2.0"></a>
</p>

</div>



## The RFT-SIRM research programme

Five repositories by Evgeny Zaprudnov form one research programme.

| Repository | Subject | Established | Open |
|---|---|---|---|
| [Evgeny-Theorem](https://github.com/RFT-SIRM/Evgeny-Theorem) (this repository) | SU(2)-connected operators on Sierpiński gaskets and simplices | Exact fourth-moment identity at every level, on the gasket and on simplices of every dimension d ≥ 2 (Lean) | Lean proofs of some finite certificates for higher moments |
| [Phi-Genesis](https://github.com/RFT-SIRM/Phi-Genesis) | Spectrum of signed and signless gasket Laplacians | Convergence of the least eigenvalue and the quadratic root-shift law (Lean) | Effective error bound, exceptional set, link to the external operator |
| [RFT-Cosmology-Genesis](https://github.com/RFT-SIRM/RFT-Cosmology-Genesis) | A scalar spectral invariant and reduced cosmology models | Exact limit of the invariant (Lean); numerically, no radiation-like phase in the radion / Wilson-line zero modes | Physical derivation of the coupling; a radiation sector |
| [Evgeny-s-Theory-of-Everything](https://github.com/RFT-SIRM/Evgeny-s-Theory-of-Everything) | Synthesis, dissertation and evidence ledger | Pinned source revisions and a claim-by-claim status record | A proved bridge between the operator families |
| [General-Field-Theory](https://github.com/RFT-SIRM/General-Field-Theory) | Charged two-component fields on the programme's graphs and their effective action | Written proofs and exact finite certificates for the trace defects of the effective action; not Lean-checked | See its OPEN_PROBLEMS.md |

The operators and models differ: a result in one repository does not carry over to another without a proof. The name “Theory of Everything” denotes the programme, not a completed physical theory.

## Research dissertation

The complete research dissertation is available here: [**DISSERTATION.md**](DISSERTATION.md) (version 3.0, including the theorem in every dimension).

---

## 1. The mathematical object

Let $SG(m)$ be the Sierpiński-gasket graph at refinement level $m$. Its numbers of vertices, edges, and elementary triangular faces are

$$
|V_m|=(3^{m+1}+3)/2,\quad |E_m|=3^{m+1},\quad |F_m|=3^m.
$$

The operators act on a two-component state at every graph vertex. Their matrix dimension is

$$
N_m=2|V_m|=3^{m+1}+3.
$$

Each oriented graph edge carries an $SU(2)$ unitary. In configuration $C$, the rotation axis attached to the flux edge of an elementary triangle cycles through $x,y,z$. The comparison configuration $C'$ keeps the graph and flux placement fixed, but uses the same $z$ axis on every triangle. Thus the second configuration is commuting, while the first carries genuinely non-commuting transport.

The comparison changes the connection structure without changing the underlying graph, its size, or the locations of the flux edges.

### The scale of the construction

The graph grows exponentially with refinement. These reference levels show how quickly the operator size increases:

- **Level 1** — 6 vertices; operator dimension: 12.
- **Level 4** — 123 vertices; operator dimension: 246.
- **Level 7** — 3,282 vertices; operator dimension: 6,564.
- **Level 10** — 88,575 vertices; operator dimension: 177,150.
- **Level 12** — 797,163 vertices; operator dimension: 1,594,326.

At level 12, the operator already acts on a space of dimension 1,594,326. The purpose of the recurrence and closed-form programme is to understand spectral quantities for this recursively growing family without treating every level as an unrelated finite matrix.

---

## 2. The central result: the fourth spectral moment

For the non-commuting configuration and its commuting control, define the fourth-moment trace defect

$$
\Delta_m(H^4,\theta)=\mathrm{Tr}(H_C(m,\theta)^4)-\mathrm{Tr}(H_{C'}(m,\theta)^4).
$$

The exact identity is

$$
\Delta_m(H^4,\theta)=-16(3^{m-1}+1)\sin^2(\theta/2),\quad m\geq1.
$$

This is the principal unconditional closed-form theorem in the repository. It is machine-checked in Lean 4 for every refinement level $m\geq1$ and every real angle $\theta$.

Normalizing by the matrix dimension gives

$$
I_m(\theta)=\Delta_m(H^4,\theta)/(3^{m+1}+3).
$$

Its exact limit is

$$
I_\infty(\theta)=-\frac{16}{9}\sin^2(\theta/2),\quad I_\infty(\pi/2)=-8/9.
$$

The proof, theorem declaration, numerical checks, and gauge-invariance record are linked below in [THEOREM.md](THEOREM.md), [VERIFICATION.md](VERIFICATION.md), and [formalization/README.md](formalization/README.md).

---

## Reading paths

| If you are | Start here |
|---|---|
| a mathematician | section 2b below, then [docs/SG_SIMPLEX_H4_PROOF.md](docs/SG_SIMPLEX_H4_PROOF.md) |
| an automated reader | [AI_READING_GUIDE.md](AI_READING_GUIDE.md) |
| a maintainer of the Lean development | [docs/LEAN_HANDOFF.md](docs/LEAN_HANDOFF.md), [formalization/README.md](formalization/README.md) |

## 2b. The higher-dimensional theorem: Sierpiński simplices, every $d\geq 2$

The same fourth-moment mechanism holds on the Sierpiński simplex graphs $SG_d(m)$, the $d$-dimensional analogue of the gasket (cells are cliques $K_{d+1}$; $d=2$ is the triangle gasket, $d=3$ the tetrahedron). It is machine-checked in Lean 4 for **every** dimension and level.

**Theorem (Lean 4, all $d\geq 2$, all $m\geq 1$).** Put one $SU(2)$ rotation by an arbitrary angle $\theta$ on the first edge of every cell, about the axis $X$, $Y$ or $Z$ according to the cell index modulo $3$, and the identity on all other edges. Let $H=D-A$ for an arbitrary diagonal $D$, and let $H_{\mathrm C}$ be the control in which every cell uses one fixed axis. With $n=d+1$,

$$
\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4=-16\,\bigl(N_{\mathrm{diff}}(d)-1\bigr)\,(d+1)^{m-1}\sin^2(\theta/2),
\qquad N_{\mathrm{diff}}(d)=\binom{d+1}{2}-\sum_{a=0}^{2}\binom{n_a}{2},
$$

where $n_a$ is the number of $k\le d$ with $k\equiv a \pmod 3$. The right-hand side is non-zero whenever $\sin(\theta/2)\neq0$, so $H$ and $H_{\mathrm C}$ are not isospectral.

In Lean the statement is `trace_defect_sg_xyz_of_axes` (the formula) and `trace_defect_sg_ne_zero_of_axes` (non-vanishing), where the choice of axes on the designated edges is a hypothesis of the theorem, in `formalization/EvgenyTheorem/SimplexArithmetic.lean`; the count is stated there as $-8\,(d+1)^{m-1}\,\mathrm{pairCount}(d+1)\sin^2(\theta/2)$ with $\mathrm{pairCount}(n)=n^2-\sum_a n_a^2-2=2(N_{\mathrm{diff}}-1)$. This identity is itself a Lean theorem, `pairCount_eq_two_mul_nDiff_sub_one` in `SimplexPairCount.lean`.

**How it is proved.** The argument is a chain of Lean modules, each with an independent numerical check in `tests/`:

| Step | Lean modules | Content |
|---|---|---|
| Algebra of $\mathrm{Tr}(D-A)^4$ | `H4Decomposition`, `H4BlockTraces`, `H4Walks`, `H4Defect` | the defect is a sum over triangles and non-degenerate 4-walks; backtracking walks and degree terms cancel |
| Rotated edges | `H4Model`, `H4Triangles`, `H4FourWalks`, `H4Rotations` | triangles do not contribute; a 4-walk contributes $-2\sin^2(\theta/2)(1-n\cdot m)$ for two opposite designated edges |
| One block | `SimplexBlock`, `SimplexBlockCells`, `SimplexBlockCount`, `SimplexBlockDefect` | graph conditions for every $d$; each admissible pair of cells is closed by exactly two walks |
| Gluing | `SimplexDecomp`, `SimplexDecompPhi`, `SimplexDecompSum`, `SimplexDecompDefect` | cycles of length at most four lie in one block; the sum over walks is a sum over blocks |
| The graph $SG_d(m)$ | `SimplexCoords`, `SimplexGlobal`, `SimplexAxes` | coordinates, the shared-corner property of blocks, the finite vertex set, the axis function |
| Final count | `SimplexArithmetic`, `SimplexPairCount` | the axes $X,Y,Z$, the count of pairs and its identity with $N_{\mathrm{diff}}$, non-vanishing |

The key geometric fact is that two blocks of $SG_d(m)$ differ by an even shift, so they share at most one vertex and it is a corner of both; every cycle of length at most four then lies inside a single block.

**Proof boundary.** The Lean development proves the theorem for the coordinate model of $SG_d(m)$ (integer barycentric coordinates, blocks shifted by even vectors). That this model is the graph built by `src/graph/sg_simplex_graph.py`, including the numbering of blocks and the order of vertices in cells, is checked by `tests/test_simplex_coords.py` for $d\le 4$, $m\le 3$, not proved in Lean. The identity $\mathrm{pairCount}(d+1)=2(N_{\mathrm{diff}}(d)-1)$ is proved in Lean (`SimplexPairCount.lean`, `pairCount_eq_two_mul_nDiff_sub_one`) and, independently, checked by `tests/test_pair_count_identity.py` ($d<120$, closed form $n<200$). The full formula is also checked directly on matrices of $SG_d(m)$ in `tests/test_simplex_xyz_defect.py`. Details: [docs/SG_SIMPLEX_H4_PROOF.md](docs/SG_SIMPLEX_H4_PROOF.md) and [AI_READING_GUIDE.md](AI_READING_GUIDE.md).

## 3. Higher spectral moments

The higher moments require separate arguments. The fourth-moment theorem does not by itself imply recurrences for the sixth, eighth, or tenth moments.

Use the notation $\Delta_m^{(p)}(\theta)$ for the trace defect at moment order $p$. For the recurrence statements, write $D_m^{(p)}(\theta)$ for the corresponding orientation-specific quantity in the Lean development.

### H⁶ — sixth moment

Lean proves the all-angle recurrence

$$
D_{m+1}^{(6)}(\theta)=3D_m^{(6)}(\theta)+C_6(\theta),\quad m\geq3.
$$

The exact finite polynomial certificate supplies the exceptional transition from level two to level three. Together, the Lean recurrence and that certificate give the all-level formula for $m\geq2$. The level-two value and coefficient are recorded in [docs/HIGHER_MOMENTS.md](docs/HIGHER_MOMENTS.md).

At $\theta=\pi$, the exact recurrence coefficient is $C_6(\pi)=5280$.

**Proof boundary:** the recurrence is inside the Lean kernel for $m\geq3$. The finite $m=2\to3$ bridge is an exact symbolic certificate, but is not yet a Lean-kernel theorem.

### H⁸ — eighth moment

Lean proves the all-angle affine recurrence

$$
D_{m+1}^{(8)}(\theta)=3D_m^{(8)}(\theta)+C_8(\theta),\quad m\geq3.
$$

An exact sparse-polynomial certificate establishes the exceptional finite transition and supplies the level-two polynomial. Together these give the explicit all-angle formula for $m\geq2$.

At $\theta=\pi$, the exact coefficient is $C_8(\pi)=277504$.

**Proof boundary:** the structural recurrence is Lean-formalized for $m\geq3$. The finite $m=2\to3$ bridge is an exact Gaussian-integer polynomial certificate, not yet a Lean-kernel theorem.

### H¹⁰ — tenth moment

The tenth-moment development includes the ordered p=10 trace expansion, exact word-stratum reductions, the gluing assembly, the two orientation recurrences, and corner-row transport through degree nine.

The radius-four glued-state diagonal transport required by the tenth-moment boundary correction is now proved in Lean for both the face-axis and fixed-axis configurations, at every level `m ≥ 4`. The theorem `H10TransportAll_proved` establishes `H10TransportAll` without additional assumptions.

Write $D_m^{(10)}(\theta)$ for the numbering-orientation defect, and let $C_{10}^{(5)}(\theta)$ be the exact level-five residual constant defined in Lean.

Lean therefore proves unconditionally

$$
D_{m+1}^{(10)}(\theta)=3D_m^{(10)}(\theta)+C_{10}^{(5)}(\theta),\quad m\geq4.
$$

Consequently, for every $m\geq5$,

$$
D_m^{(10)}(\theta)=3^{m-5}(D_5^{(10)}(\theta)+C_{10}^{(5)}(\theta)/2)-C_{10}^{(5)}(\theta)/2.
$$

Both the recurrence and the affine formula are machine-checked for every real angle. The level-five constant remains an exact finite trace expression; it has not yet been reduced to an explicit trigonometric polynomial. Thus the H¹⁰ affine theorem is unconditional, while its correction coefficient is retained in exact trace form.

The relevant Lean modules are `GlueTrace10`, `GlueRows10`, `FinalOrient10`, and `FinalClosed10`. The transport and final theorem names are listed in [docs/HIGHER_MOMENTS.md](docs/HIGHER_MOMENTS.md).

### H¹² — twelfth moment

Write $D_m^{(12)}(\theta)$ for the numbering-orientation defect and $C_{12}(\theta)$ for the exact finite residual defined in Lean. For every real $\theta$, Lean proves

$$
D_{m+1}^{(12)}(\theta)=3D_m^{(12)}(\theta)+C_{12}(\theta),\quad m\geq3,
$$

the finite bridge $D_4^{(12)}=3D_3^{(12)}+C_{12}$, and consequently, for every $m\geq3$,

$$
D_m^{(12)}(\theta)=3^{m-3}(D_3^{(12)}(\theta)+C_{12}(\theta)/2)-C_{12}(\theta)/2.
$$

With $c=\cos(\theta/2)$ and $s=\sin(\theta/2)$, exact integer-arithmetic certificates identify $D_3^{(12)}=32s^2Q_3(c,s)$ and $C_{12}=-64s^2Q_{12}(c,s)$, so that

$$
D_m^{(12)}(\theta)=32s^2\Big(3^{m-3}\big(Q_3-Q_{12}\big)+Q_{12}\Big),\quad m\geq3.
$$

These two finite identities are exact symbolic certificates, checked by `tests/test_p12_explicit_closed_form.py`, `tests/test_p12_level4_base_bridge.py` and `tests/test_p12_level5_affine_constant.py`; they are not yet Lean-kernel theorems. The polynomials $Q_3$ and $Q_{12}$, the theorem names and the proof boundary are in [docs/HIGHER_MOMENTS.md](docs/HIGHER_MOMENTS.md).

---

## 4. What the project establishes

| Result | Status | Evidence boundary |
|---|---|---|
| H⁴ exact closed form | **Unconditional theorem** | Lean-checked for all $m\geq1$ and all $\theta$. |
| Normalized H⁴ limit | **Exact formula** | Follows from the closed form and graph dimension. |
| H⁶ recurrence | **Lean theorem for $m\geq3$** | Finite level-two transition supplied by exact symbolic arithmetic. |
| H⁶ closed form for $m\geq2$ | **Lean recurrence + exact certificate** | The exceptional bridge is not yet in the Lean kernel. |
| H⁸ recurrence | **Lean theorem for $m\geq3$** | Finite level-two transition supplied by exact sparse-polynomial arithmetic. |
| H⁸ closed form for $m\geq2$ | **Lean recurrence + exact certificate** | The exceptional bridge is not yet in the Lean kernel. |
| H¹⁰ affine form | **Unconditional Lean theorem** | Degree-nine radius-four diagonal transport is proved for both configurations; the exact level-five trace correction is retained. |
| H¹² recurrence and affine form for $m\geq3$ | **Lean theorem** | $D_3$ and $C_{12}$ are kept as exact finite trace expressions. |
| H¹² explicit polynomial form | **Lean recurrence + exact certificate** | $D_3=32s^2Q_3$ and $C_{12}=-64s^2Q_{12}$ are exact symbolic certificates; not yet in the Lean kernel. |
| H⁶ path-class cancellation on $SG(1)$ | **Exact finite-level result** | Single- and two-triangle classes vanish; the all-three-triangle class contributes. |
| Arbitrary real $SU(2)$ axes | **Lean-kernel module** | `GeneralAxes.lean`: `RealAxis3`, the Hermitian Pauli matrix of a real unit vector, rotation, adjoint and unitarity identities. |
| One-flux-edge operator for arbitrary axes | **Lean-kernel module** | `GeneralAxesOperator.lean`: restriction to the X/Y/Z operator, unitarity of every edge unitary, degree identity, zero-angle axis independence. |
| Multiedge operator (all three directed sides of every face) | **Lean module** | `GeneralAxesMultiedge.lean`: face-side blocks, directed face-side cycle classification, ordered trace sums. |
| Multiedge H⁴, H⁶, H⁸ defects for independent side angles $(\theta_1,\theta_2,\theta_3)$ | **Exact finite certificates** | Fourier tables in $(\theta_1/2,\theta_2/2,\theta_3/2)$ verified on full product grids: H⁴ at $m=1,\dots,4$, H⁶ at $m=2,\dots,4$, H⁸ at $m=2,3$; exact checks on sampled points also at $m=5$ (H⁶) and $m=4,5$ (H⁸). |
| Single-flux-edge closed forms in the geometric orientation | **Exact finite checks** | H⁴ for $m\geq1$ and H⁶, H⁸ for $m\geq2$, compared with the index-orientation theorems in `docs/MULTIEDGE_COMPARISON.md`. |
| Sierpiński simplex graphs $SG_d(m)$, any dimension $d$ | **Python module with exact tests** | `sg_simplex_graph.py`: $d=2$ reproduces `sg_graph.py` index for index at $m=1,\dots,6$; vertex, edge and cell counts checked for $d=1,\dots,4$. |
| $SU(2)$ operator on $SG_d(m)$: fourth moment | **Exact finite certificates; written proof** | One flux edge per cell: $\Delta_4=-16\,(N_{\mathrm{diff}}(d)-1)(d+1)^{m-1}\sin^2(\theta/2)$ for the axes $X,Y,Z$ by cell index modulo 3, and for arbitrary unit axes a sum of $1-n_i\cdot n_j$ over the pairs of cells of each level-one block (`docs/SG3D_H4_DEFECT.md`). Exact identities at nine rational angle nodes for $d=2,\dots,9$ on several levels; the proof for all $d$ and $m$ is written out in `docs/SG_SIMPLEX_H4_PROOF.md`. |
| $SU(2)$ operator on $SG_d(m)$: sixth moment | **Exact finite certificates** | $\Delta_6=2a_0s^2+4a_1cs^2-4b_3s^3$ with integer coefficients that are affine in $(d+1)^m$ for $m\ge2$; for arbitrary axes a sum over level-one blocks whose weights depend on the block type and are polynomial in $d$ (`docs/SG3D_H6_DEFECT.md`, `docs/SG3D_H6_BLOCK_LAW.md`). Exact checks for $d=2,\dots,6$, up to $m=5$ for $d=2$ and $m=3$ for $d=3,4$. |
| $SU(2)$ operator on $SG_d(m)$: all edges rotated, level one | **Exact finite certificates** | For arbitrary unit axes, $\Delta_4=\sum_k a_k\cos k\varphi+\sum_k b_k\sin k\varphi$, where $a_k$ has degree at most 2 in the Gram entries $n_i\cdot n_j$ and $b_k$ is linear in the determinants $\det(n_i,n_j,n_l)$, with integer coefficients (`docs/SG3D_H4_DEFECT.md`). Exact identities at nine rational angle nodes for $d=2,3$ and several axis assignments. |
| Sixth-moment block law: type rule, glued corners, no cross-block terms | **Exact finite certificates; written arguments** | The type of a level-one block is determined by the degrees of its corners 0 and 1 and by the 6-cycles through the path $v_0m_{01}v_1$ that leave the block. The weights are polynomials in $d$ and in the numbers $p_0,p_1$ of outside neighbours of the two corners, independent of the degrees of these neighbours, checked exactly for $d=2,\dots,5$. The closed 6-walks that meet two blocks are enumerated to show that no term couples different blocks (`docs/SG3D_H6_TYPE_RULE.md`, `docs/SG3D_H6_NO_CROSS_BLOCK.md`). |
| Simplex graph counts, axis pairs, holonomy trace | **Lean-kernel modules** | `SimplexCounts.lean` and `SimplexAxisPairs.lean` (core library): cell, edge and vertex counts, and the position independence of the number of cell pairs with different axes. `SimplexAxisTrace.lean`: $\mathrm{Tr}(U_nU_m^\dagger)=2\cos^2(\theta/2)+2\sin^2(\theta/2)\,n\cdot m$ for real axes. |

A finite exact certificate, a numerical regression, and a Lean-kernel theorem are not interchangeable. The documentation preserves these proof boundaries explicitly.

---

## 5. The formal and computational programme

The repository brings together several complementary forms of work.

**Graph and operator construction.** The finite Sierpiński-gasket graphs, their indexing conventions, the $SU(2)$ connection, the non-commuting operator, and its commuting control are implemented in the Python source and formalized in Lean.

**Exact trace calculations.** The computational directory contains exact finite certificates, trace-word counts, reduction ledgers, and supporting calculations for the higher moments.

**Lean 4 proof.** The formalization contains the kernel-checked fourth-moment theorem and the higher-moment recurrence, gluing, orientation, and transport results. For H10, radius-four diagonal transport is proved for both configurations at every level m ≥ 4; consequently, the affine recurrence is an unconditional Lean theorem for m ≥ 4, and the affine closed form is an unconditional Lean theorem for m ≥ 5, for every real θ. The H6 and H8 finite base transitions remain exact certificates outside the Lean kernel. The proof boundaries and theorem names are stated next to the corresponding results.

**Arbitrary axes and the multiedge model.** The $SU(2)$ rotations are extended from the X/Y/Z axes to arbitrary real unit vectors in Lean, and the original one-flux-edge operator is recovered as the X/Y/Z restriction. A separate multiedge operator carries rotations on all three directed sides of every elementary triangle with independent angles; its fourth, sixth and eighth trace defects have exact arithmetic certificates, and `docs/MULTIEDGE_COMPARISON.md` sets them beside the index-orientation theorems with the two orientation conventions kept distinct.

**Dimension.** `src/graph/sg_simplex_graph.py` builds the Sierpiński simplex graph of every dimension $d$ from one recursive construction; $d=2$ is the triangle graph used throughout and $d=3$ is the Sierpiński tetrahedron graph. On these graphs the $SU(2)$ operator with one rotated edge per cell has exact fourth- and sixth-moment defects with closed forms in $d$ and $m$, including the tetrahedron case $\Delta_4=-16\cdot4^m\sin^2(\theta/2)$.

**Reproducibility.** Tests, data, environment notes, and verification documents record how to repeat the computational checks. The chronological research journals preserve the sequence of proof work and mathematical decisions.

This is a research programme about a recursively defined family of large non-commutative operators. Its scale comes from the graph hierarchy and its spectral structure; its credibility comes from keeping the mathematical statements, proof assumptions, exact certificates, and numerical evidence distinguishable and inspectable.

---

## 6. Repository map

The tree below is synchronized with the current `main` branch. It includes the research journals, exact certificates, current H¹⁰ modules, source code, tests, and supporting data.

```text
Evgeny-Theorem/
├── README.md
├── THEOREM.md
├── VERIFICATION.md
├── CITATION.cff
├── LICENSE
├── NOTICE
├── .nojekyll
├── .github/workflows/
│   ├── lean-formalization.yml
│   └── tests.yml
├── computational/
│   ├── corner_power_report.py
│   ├── higher_moment_multiedge_cubic.py
│   ├── higher_moment_pi_certificate.py
│   ├── multiedge_p4_exact_certificate.py
│   ├── multiedge_p6_exact_certificate.py
│   ├── multiedge_p8_exact_certificate.py
│   ├── multiedge_single_edge_closed_forms.py
│   ├── p6_level3_orientation_certificate.py
│   ├── p8_base_certificate.py
│   ├── sg_simplex_cycle_inventory.py
│   ├── sg_simplex_h4_all_edges_level_one.py
│   ├── sg_simplex_h4_cycle_expansion.py
│   ├── sg_simplex_h4_exact_certificate.py
│   ├── sg_simplex_h4_general_axes.py
│   ├── sg_simplex_h6_block_law.py
│   ├── sg_simplex_h6_corner_model.py
│   ├── sg_simplex_h6_exact_certificate.py
│   ├── sg_simplex_h6_lumped_leaves.py
│   ├── sg_simplex_h6_no_cross_block.py
│   ├── sg_simplex_h6_type_rule.py
│   ├── trace_word_counts.py
│   ├── trace_word_inventory_p6_p8_p10.json
│   └── trace_word_reduction_ledger_p6_p8_p10.json
├── data/
│   ├── raw/
│   │   ├── README.md
│   │   └── SG_spectra_levels4-6.csv
│   └── spectra/
│       └── plain_sg_spectra_levels1-6.csv
├── docs/
│   ├── EXACT_VERIFICATION.md
│   ├── HIGHER_MOMENTS.md
│   ├── LEAN_PLAN_GENERAL_M.md
│   ├── LEAN_ROADMAP.md
│   ├── MULTIEDGE_COMPARISON.md
│   ├── ORIENTATION_NOTE.md
│   ├── PROOF.md
│   ├── SG3D_H4_DEFECT.md
│   ├── SG3D_H6_BLOCK_LAW.md
│   ├── SG3D_H6_DEFECT.md
│   ├── SG3D_H6_NO_CROSS_BLOCK.md
│   ├── SG3D_H6_TYPE_RULE.md
│   ├── SG_SIMPLEX_H4_PROOF.md
│   ├── SPLIT_AUTOMATON.md
│   └── index.html
├── formalization/
│   ├── README.md
│   ├── EvgenyTheorem.lean
│   ├── HIGHER_MOMENT_RESEARCH_LOG.md
│   ├── PROOF_WORK_LOG.md
│   ├── .gitignore
│   ├── .gitkeep
│   ├── .github/workflows/
│   │   ├── create-release.yml
│   │   ├── lean_action_ci.yml
│   │   └── update.yml
│   └── EvgenyTheorem/
│       ├── Graph/
│       │   ├── Faces.lean
│       │   └── Sierpinski.lean
│       ├── Algebra.lean
│       ├── AlgebraTilde.lean
│       ├── BaseCase.lean
│       ├── BaseCaseTheorem.lean
│       ├── CornerFaces.lean
│       ├── CornerLocality.lean
│       ├── DegSplit.lean
│       ├── EdgeCopies.lean
│       ├── EdgeSplit.lean
│       ├── EdgeStep.lean
│       ├── FinalArith.lean
│       ├── FinalClosed10.lean
│       ├── FinalOrient.lean
│       ├── FinalOrient10.lean
│       ├── FinalTheorem.lean
│       ├── FinalTilde.lean
│       ├── FlipB.lean
│       ├── FlipC.lean
│       ├── FlipCount.lean
│       ├── FlipFaces.lean
│       ├── FluxSplit.lean
│       ├── GeneralAxes.lean
│       ├── GeneralAxesMultiedge.lean
│       ├── GeneralAxesOperator.lean
│       ├── GlueAlg.lean
│       ├── GlueBridge.lean
│       ├── GlueCorner.lean
│       ├── GlueCornerCube.lean
│       ├── GlueCornerData.lean
│       ├── GlueCornerGeom.lean
│       ├── GlueCornerSum.lean
│       ├── GlueCornerTri.lean
│       ├── GlueCornerU.lean
│       ├── GlueK.lean
│       ├── GlueRows10.lean
│       ├── GlueSG.lean
│       ├── GlueTrace.lean
│       ├── GlueTrace10.lean
│       ├── ListOrder.lean
│       ├── Locality.lean
│       ├── OpSplit1.lean
│       ├── OpSplit2.lean
│       ├── OpSplit3.lean
│       ├── Operator.lean
│       ├── OrientSq.lean
│       ├── Orientation.lean
│       ├── PairUnit.lean
│       ├── PointModel1.lean
│       ├── PointModel2.lean
│       ├── SGStruct.lean
│       ├── SU2.lean
│       ├── SanityChecks.lean
│       ├── SanityChecksLevel4.lean
│       ├── Setup.lean
│       ├── SimplexAxisPairs.lean
│       ├── SimplexAxisTrace.lean
│       ├── SimplexCounts.lean
│       ├── TildeBase.lean
│       ├── TildeEntries.lean
│       ├── TraceExpand.lean
│       ├── VertexIndex.lean
│       └── VertexOrder.lean
├── reproducibility/
│   ├── environment.md
│   ├── regenerate_figures.py
│   └── requirements.txt
├── src/
│   ├── graph/
│   │   ├── __init__.py
│   │   ├── sg_graph.py
│   │   └── sg_simplex_graph.py
│   ├── moments/
│   │   ├── __init__.py
│   │   └── moments.py
│   ├── operators/
│   │   ├── __init__.py
│   │   └── operators.py
│   └── su2/
│       ├── __init__.py
│       └── su2_utils.py
├── tests/
│   ├── general_m_structure_check.py
│   ├── orientation_check.py
│   ├── test_bounded_formula.py
│   ├── test_corner_power_report.py
│   ├── test_exact_symbolic.py
│   ├── test_gauge_invariance.py
│   ├── test_heldout.py
│   ├── test_higher_moment_pi_sparse.py
│   ├── test_higher_moments.py
│   ├── test_history_automaton.py
│   ├── test_lean_python_graph_conventions.py
│   ├── test_levels.py
│   ├── test_multiedge_p4_exact_certificate.py
│   ├── test_multiedge_p6_exact_certificate.py
│   ├── test_multiedge_p8_exact_certificate.py
│   ├── test_multiedge_single_edge_closed_forms.py
│   ├── test_path_class_h6.py
│   ├── test_recursion_mechanism.py
│   ├── test_sg_simplex_axis_pairs.py
│   ├── test_sg_simplex_block_structure.py
│   ├── test_sg_simplex_cycle_inventory.py
│   ├── test_sg_simplex_graph.py
│   ├── test_sg_simplex_h4_all_edges_level_one.py
│   ├── test_sg_simplex_h4_cycle_expansion.py
│   ├── test_sg_simplex_h4_exact_certificate.py
│   ├── test_sg_simplex_h4_general_axes.py
│   ├── test_sg_simplex_h6_block_law.py
│   ├── test_sg_simplex_h6_corner_model.py
│   ├── test_sg_simplex_h6_exact_certificate.py
│   ├── test_sg_simplex_h6_lumped_leaves.py
│   ├── test_sg_simplex_h6_no_cross_block.py
│   ├── test_sg_simplex_h6_type_rule.py
│   ├── test_split_automaton.py
│   ├── test_theta.py
│   └── test_trace_word_counts.py
```

### Reading guide

| Document | What it contains |
|---|---|
| [THEOREM.md](THEOREM.md) | Mathematical statement of the fourth-moment theorem and its scope. |
| [VERIFICATION.md](VERIFICATION.md) | Refinement tables, held-out checks, gauge test, and reproduction commands. |
| [docs/PROOF.md](docs/PROOF.md) | Human-readable proof of the fourth-moment identity. |
| [docs/EXACT_VERIFICATION.md](docs/EXACT_VERIFICATION.md) | Exact symbolic verification and the local mechanism. |
| [docs/SPLIT_AUTOMATON.md](docs/SPLIT_AUTOMATON.md) | Recursive split rule and its structural explanation. |
| [docs/HIGHER_MOMENTS.md](docs/HIGHER_MOMENTS.md) | Full H⁶, H⁸, H¹⁰, and H¹² formulas and proof boundaries. |
| [docs/MULTIEDGE_COMPARISON.md](docs/MULTIEDGE_COMPARISON.md) | Multiedge model beside the one-flux-edge theorems, both orientation conventions, closed forms and certificates. |
| [docs/SG3D_H4_DEFECT.md](docs/SG3D_H4_DEFECT.md) | Fourth-moment defect of the $SU(2)$ operator on Sierpiński simplex graphs: models, closed forms, certificates. |
| [docs/SG_SIMPLEX_H4_PROOF.md](docs/SG_SIMPLEX_H4_PROOF.md) | Proof of the one-flux-edge fourth-moment formula for all $d$ and $m$. |
| [docs/SG3D_H6_DEFECT.md](docs/SG3D_H6_DEFECT.md) | Sixth-moment defect on simplex graphs: closed form and integer tables. |
| [docs/SG3D_H6_BLOCK_LAW.md](docs/SG3D_H6_BLOCK_LAW.md) | Block law for the sixth-moment defect with arbitrary axes and weights as polynomials in $d$. |
| [docs/SG3D_H6_TYPE_RULE.md](docs/SG3D_H6_TYPE_RULE.md) | Where the block types of the sixth-moment law come from, glued corners as outside neighbours, weights as polynomials in $p_0,p_1$, and the lumped-neighbour explanation. |
| [docs/SG3D_H6_NO_CROSS_BLOCK.md](docs/SG3D_H6_NO_CROSS_BLOCK.md) | Why the sixth-moment defect has no terms coupling different blocks. |
| [formalization/README.md](formalization/README.md) | Lean theorem, proof architecture, build command, and module map. |
| [formalization/HIGHER_MOMENT_RESEARCH_LOG.md](formalization/HIGHER_MOMENT_RESEARCH_LOG.md) | Chronological higher-moment research journal. |
| [formalization/PROOF_WORK_LOG.md](formalization/PROOF_WORK_LOG.md) | Chronological Lean proof-development journal. |

---

## 7. Reproduce the checks

From a clean checkout:

```bash
git clone https://github.com/RFT-SIRM/Evgeny-Theorem.git
cd Evgeny-Theorem
python3 -m venv .venv
source .venv/bin/activate
pip install -r reproducibility/requirements.txt
pytest tests/ -m "not slow" -v
pytest tests/ -m slow -v
lake build
```

The Python workflow runs the fast and slow suites on Python 3.11 and 3.12. The Lean workflow builds the formalization when Lean sources or the toolchain configuration change. A passing workflow certifies only the checks it actually executes.

---

## Authorship and research record

**Evgeny Zaprudnov**  
*Author of Evgeny's Theorem and originator of the mathematical research programme recorded in this repository.*

Sierpiński Gasket · Non-commutative SU(2) Connection · Spectral Moments · Lean 4

---

## License

Apache License 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
