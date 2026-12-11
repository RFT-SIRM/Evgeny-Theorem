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

Remaining:

* Existence of the axis function `ax` with `hax` (choice; uniqueness of the block of a designated
  edge follows from `same_block_of_edge`), so that `trace_defect_sg` is not vacuous.
* Axes `X, Y, Z` by global cell index `c = (d+1) b + i` (`c % 3`), so that `n_i . n_j` is `1` for
  equal and `0` for different axes; then `pairSum` is `-2 sin^2 (theta/2)` times the number of
  ordered pairs with different axes (`SimplexAxisPairs.lean` gives it independent of the block).
  Sum over the `(d+1)^(m-1)` blocks: `-16 sin^2 (theta/2) (d+1)^(m-1) (N_diff - 1)`.
* Conclusion: this is non-zero for `d >= 2`, `m >= 2`, `sin(theta/2) != 0`.

Working method: change by patch (`git apply --check`, run the test, then commit and push a branch);
core-library files can be compiled locally with a Lean 4.33.1 toolchain (download the release
archive from GitHub), Mathlib files only in CI. Core Lean has no `split_ifs`/`by_contra`; use
`split at`/`by_cases`. Commit messages and PR texts must not mention the tool that wrote them.
