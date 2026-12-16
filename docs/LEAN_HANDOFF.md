# Lean formalization of the simplex H^4 theorem: state and next steps

Pipeline (all under `formalization/EvgenyTheorem/`, see `docs/SG_SIMPLEX_H4_PROOF.md`):

1. Algebra: `H4Decomposition`, `H4BlockTraces`, `H4Walks`, `H4Defect`, `H4Model`, `H4Triangles`,
   `H4FourWalks`, `H4Rotations` give `trace_defect_H4_rotations` for any graph with three graph
   conditions (triangles, consecutive designated edges, orientation).
2. One block: `SimplexBlock` (conditions, core Lean), `SimplexBlockCells`, `SimplexBlockCount`,
   `SimplexBlockDefect` give `trace_defect_block` (`m = 1`).
3. Gluing: `SimplexDecomp` (cycles of length <= 4 lie in one block), `SimplexDecompPhi`,
   `SimplexDecompSum`, `SimplexDecompDefect` give `trace_defect_glued`.
4. `SG_d(m)`: `SimplexCoords` (coordinates, Fact 1, core Lean), `SimplexGlobal`
   (`trace_defect_sg`: finite vertex type and the defect formula).

Done at the end: `SimplexAxes` (the axis function exists) and `SimplexArithmetic`
(`trace_defect_sg_xyz`: with the axes `X, Y, Z` by cell index, `Tr H^4 - Tr H_C^4 =
-8 (d+1)^(m-1) pairCount (d+1) sin^2 (theta/2)`; `trace_defect_sg_ne_zero`: this is non-zero for
`d >= 2` and `sin (theta/2) != 0`, so `H` and the control `H_C` are not isospectral).

Citable forms: `trace_defect_sg_xyz_of_axes` and `trace_defect_sg_ne_zero_of_axes` state the choice of axes
as a hypothesis (`trace_defect_sg_xyz` only asserts that a suitable axis function exists).

Closed: `SimplexPairCount.lean` proves `pairCount (d+1) = 2 (N_diff d - 1)` (`pairCount_eq_two_mul_nDiff_sub_one`), so the formula of the paper follows from `trace_defect_sg_xyz`. Nothing in the simplex development is open in Lean; the only test-checked link is the agreement of the coordinate model with `src/graph/sg_simplex_graph.py`.

Working method: change by patch (`git apply --check`, run the test, then commit and push a branch);
core-library files can be compiled locally with a Lean 4.33.1 toolchain (download the release
archive from GitHub), Mathlib files only in CI. Core Lean has no `split_ifs`/`by_contra`; use
`split at`/`by_cases`. Commit messages and PR texts must not mention the tool that wrote them.

## Closed: the identity `pairCount (d+1) = 2 (N_diff d - 1)`

Proved in `SimplexPairCount.lean`: class sizes `resCount`, pairs with equal axes are the sum of squares of the class sizes, complement in `Fin n x Fin n`, removal of `(0,1)` and `(1,0)`, the identity `2 C(k,2) + k = k^2`, and linear arithmetic.
