import EvgenyTheorem.H4Walks

/-!
# The H⁴ defect as a sum over triangles and non-degenerate 4-walks

Step 1 of `docs/SG_SIMPLEX_H4_PROOF.md`, final form. Let `U` and `U'` be two families of edge
blocks with the same adjacency `adj`, unitary on edges (`U x y * U y x = adj x y • 1`) and with
zero diagonal blocks. For a diagonal `D = blockDiag d`,

  Tr (D - A)⁴ - Tr (D - A')⁴
    = -4 Σ_{x,z,y} dₓ (Tr (U x y * U y z * U z x) - Tr (U' x y * U' y z * U' z x))
      + Σ_{x,w,z,y; x ≠ z, y ≠ w} (Tr (U x y * U y z * U z w * U w x) - Tr (U' ...)).

The terms `Σ dᵢ⁴`, `Tr (D² A²)`, `Tr (D A D A)` and the walks that backtrack (`x = z` or `y = w`)
are the same for `U` and `U'`, so they cancel.
-/

namespace EvgenyTheorem

open Matrix

section H4Defect

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

/-- `Tr (D - A)⁴` for the block matrices, from `trace_sub_pow4_diagonal`. -/
theorem trace_sub_pow4_block (d : V → ℂ) (U : V → V → Matrix c c ℂ) (hdiag : ∀ x, U x x = 0) :
    Matrix.trace ((blockDiag d - blockOp U) * (blockDiag d - blockOp U) *
        (blockDiag d - blockOp U) * (blockDiag d - blockOp U)) =
      ∑ p : V × c, d p.1 ^ 4
        + 4 * Matrix.trace (blockDiag d * blockDiag d * blockOp U * blockOp U)
        + 2 * Matrix.trace (blockDiag d * blockOp U * blockDiag d * blockOp U)
        - 4 * Matrix.trace (blockDiag d * blockOp U * blockOp U * blockOp U)
        + Matrix.trace (blockOp U * blockOp U * blockOp U * blockOp U) := by
  have hA : ∀ p : V × c, blockOp U p p = 0 := by
    intro p
    simp [blockOp, hdiag]
  exact trace_sub_pow4_diagonal (fun p : V × c => d p.1) (blockOp U) hA

/-- The difference of the walk traces of `U` and `U'` vanishes on the backtracking walks. -/
theorem trace4_diff_degenerate (U U' : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ))
    (hU' : ∀ x y, U' x y * U' y x = adj x y • (1 : Matrix c c ℂ)) (x w z y : V) :
    Matrix.trace (U x y * U y z * U z w * U w x) -
        Matrix.trace (U' x y * U' y z * U' z w * U' w x) =
      if x ≠ z ∧ y ≠ w then
        (Matrix.trace (U x y * U y z * U z w * U w x) -
          Matrix.trace (U' x y * U' y z * U' z w * U' w x))
      else 0 := by
  by_cases hxz : x = z
  · subst hxz
    rw [trace_holonomy4_backtrack_first U adj hU, trace_holonomy4_backtrack_first U' adj hU']
    simp
  · by_cases hyw : y = w
    · subst hyw
      rw [trace_holonomy4_backtrack_second U adj hU, trace_holonomy4_backtrack_second U' adj hU']
      simp
    · simp [hxz, hyw]

/-- **The H⁴ defect as walk sums.** -/
theorem trace_defect_H4 (d : V → ℂ) (U U' : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ))
    (hU' : ∀ x y, U' x y * U' y x = adj x y • (1 : Matrix c c ℂ))
    (hdiag : ∀ x, U x x = 0) (hdiag' : ∀ x, U' x x = 0) :
    Matrix.trace ((blockDiag d - blockOp U) * (blockDiag d - blockOp U) *
        (blockDiag d - blockOp U) * (blockDiag d - blockOp U)) -
      Matrix.trace ((blockDiag d - blockOp U') * (blockDiag d - blockOp U') *
        (blockDiag d - blockOp U') * (blockDiag d - blockOp U')) =
      -4 * ∑ x, ∑ z, ∑ y, d x * (Matrix.trace (U x y * U y z * U z x) -
          Matrix.trace (U' x y * U' y z * U' z x))
        + ∑ x, ∑ w, ∑ z, ∑ y,
            (if x ≠ z ∧ y ≠ w then
              (Matrix.trace (U x y * U y z * U z w * U w x) -
                Matrix.trace (U' x y * U' y z * U' z w * U' w x))
            else 0) := by
  have hC : (∑ x, ∑ z, ∑ y, d x * Matrix.trace (U x y * U y z * U z x)) -
        (∑ x, ∑ z, ∑ y, d x * Matrix.trace (U' x y * U' y z * U' z x)) =
      ∑ x, ∑ z, ∑ y, d x * (Matrix.trace (U x y * U y z * U z x) -
          Matrix.trace (U' x y * U' y z * U' z x)) := by
    simp only [← Finset.sum_sub_distrib, mul_sub]
  have hF : (∑ x, ∑ w, ∑ z, ∑ y, Matrix.trace (U x y * U y z * U z w * U w x)) -
        (∑ x, ∑ w, ∑ z, ∑ y, Matrix.trace (U' x y * U' y z * U' z w * U' w x)) =
      ∑ x, ∑ w, ∑ z, ∑ y,
        (if x ≠ z ∧ y ≠ w then
          (Matrix.trace (U x y * U y z * U z w * U w x) -
            Matrix.trace (U' x y * U' y z * U' z w * U' w x))
        else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ =>
      Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))))
    exact trace4_diff_degenerate U U' adj hU hU' x w z y
  rw [trace_sub_pow4_block d U hdiag, trace_sub_pow4_block d U' hdiag',
    trace_blockDiag_sq_mul_sq_of_unitary d U adj hU,
    trace_blockDiag_sq_mul_sq_of_unitary d U' adj hU',
    trace_blockDiag_alt_two_of_unitary d U adj hU,
    trace_blockDiag_alt_two_of_unitary d U' adj hU',
    trace_blockDiag_mul_cube d U, trace_blockDiag_mul_cube d U',
    trace_blockOp_pow_four U, trace_blockOp_pow_four U']
  linear_combination (-4 : ℂ) * hC + hF

end H4Defect

end EvgenyTheorem
