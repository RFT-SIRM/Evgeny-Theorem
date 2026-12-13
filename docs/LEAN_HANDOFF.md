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

Remaining (presentation only): relate `pairCount n` to `2 (N_diff - 1)` with the list count
`diffAxisPairs` of `SimplexAxisPairs.lean`, and state the final theorem in the form of the paper.

Working method: change by patch (`git apply --check`, run the test, then commit and push a branch);
core-library files can be compiled locally with a Lean 4.33.1 toolchain (download the release
archive from GitHub), Mathlib files only in CI. Core Lean has no `split_ifs`/`by_contra`; use
`split at`/`by_cases`. Commit messages and PR texts must not mention the tool that wrote them.

## Plan: closing the identity `pairCount (d+1) = 2 (N_diff d - 1)` in Lean

The Lean theorem `trace_defect_sg_xyz` is stated with `pairCount n` (`SimplexArithmetic.lean`).
The paper writes `N_diff(d) = C(d+1,2) - sum_a C(n_a,2)` with `n_a = #{k <= d : k % 3 = a}`; the
identity `pairCount (d+1) = 2 (N_diff - 1)` is checked by `tests/test_pair_count_identity.py` but is not
yet a Lean theorem. Plan (Mathlib, new file `SimplexPairCount.lean` importing `SimplexArithmetic`):

1. `resCount n a := (Finset.univ.filter fun i : Fin n => i.val % 3 = a).card`, and
   `sum_resCount : sum_{a < 3} resCount n a = n` (`Finset.card_eq_sum_card_fiberwise` with `f i = i % 3`).
2. `equalCount n := #{(i,j) : i % 3 = j % 3} = sum_{a < 3} (resCount n a)^2`: fibers over `a` are products
   `A_a x A_a` (`Finset.card_product`).
3. `differCount n = n^2 - equalCount n` (complement in `Fin n x Fin n`), and for `n >= 2`
   `pairCount n = differCount n - 2` (the pairs `(0,1)`, `(1,0)` differ in residue and are removed).
4. `2 * choose k 2 + k = k * k` (induction with `Nat.choose_succ_succ`), hence
   `2 * N_diff = n^2 - sum_a (resCount n a)^2` and `pairCount n = 2 * (N_diff - 1)`.
5. State `trace_defect_sg_final` with `N_diff` in place of `pairCount` and update the README
   (section 2b, proof boundary) and `docs/FOR_EVERYONE*.md` (table of facts).
