import EvgenyTheorem.TraceExpand

/-!
# Algebraic decomposition of `Tr ((D - A)⁴)` for diagonal `D`

Step 1 of `docs/SG_SIMPLEX_H4_PROOF.md`. For a diagonal matrix `D = diag d` and a matrix `A` with
zero diagonal,

  Tr (D - A)⁴ = Σ dᵢ⁴ + 4 Tr (D² A²) + 2 Tr (D A D A) - 4 Tr (D A³) + Tr A⁴,

because `Tr (D³ A) = 0`. The two middle terms are written as sums over the entries of `A`:

  Tr (D² A²)  = Σᵢ dᵢ² Σⱼ Aᵢⱼ Aⱼᵢ,
  Tr (D A D A) = Σᵢ Σⱼ dᵢ dⱼ Aᵢⱼ Aⱼᵢ.

The index type is arbitrary, so the statements apply to the block matrices of the construction
(index type `vertex × C2`, `d` the degree composed with the first projection).
-/

namespace EvgenyTheorem

open Matrix

section H4Decomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Tr (diag d * M) = Σ dᵢ Mᵢᵢ`. -/
theorem trace_diagonal_mul_eq_sum (d : n → ℂ) (M : Matrix n n ℂ) :
    Matrix.trace (Matrix.diagonal d * M) = ∑ i, d i * M i i := by
  first
    | (simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]; done)
    | (unfold Matrix.trace
       refine Finset.sum_congr rfl (fun i _ => ?_)
       simp [Matrix.diag_apply, Matrix.diagonal_mul])

/-- The cube of a diagonal matrix is the diagonal matrix of cubes. -/
theorem diagonal_mul_self_mul_self (d : n → ℂ) :
    Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d =
      Matrix.diagonal (fun i => d i * d i * d i) := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

/-- `Tr (D⁴) = Σ dᵢ⁴` for a diagonal `D`. -/
theorem trace_diagonal_pow_four (d : n → ℂ) :
    Matrix.trace (Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d) =
      ∑ i, d i ^ 4 := by
  rw [diagonal_mul_self_mul_self, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- `Tr (D³ A) = 0` when `D` is diagonal and `A` has zero diagonal. -/
theorem trace_diagonal_cube_mul_zero_diag (d : n → ℂ) (A : Matrix n n ℂ)
    (hA : ∀ i, A i i = 0) :
    Matrix.trace (Matrix.diagonal d * Matrix.diagonal d * Matrix.diagonal d * A) = 0 := by
  rw [diagonal_mul_self_mul_self, trace_diagonal_mul_eq_sum]
  simp [hA]

/-- `Tr (D² A²) = Σᵢ dᵢ² Σⱼ Aᵢⱼ Aⱼᵢ`. -/
theorem trace_diagonal_sq_mul_sq (d : n → ℂ) (A : Matrix n n ℂ) :
    Matrix.trace (Matrix.diagonal d * Matrix.diagonal d * A * A) =
      ∑ i, d i * d i * ∑ j, A i j * A j i := by
  have h : Matrix.diagonal d * Matrix.diagonal d * A * A =
      Matrix.diagonal (fun i => d i * d i) * (A * A) := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.mul_assoc _ _ _
  rw [h, trace_diagonal_mul_eq_sum]
  simp only [Matrix.mul_apply]

/-- `Tr (D A D A) = Σᵢ Σⱼ dᵢ dⱼ Aᵢⱼ Aⱼᵢ`. -/
theorem trace_diagonal_alt_two (d : n → ℂ) (A : Matrix n n ℂ) :
    Matrix.trace (Matrix.diagonal d * A * Matrix.diagonal d * A) =
      ∑ i, ∑ j, d i * d j * (A i j * A j i) := by
  have h : Matrix.diagonal d * A * Matrix.diagonal d * A =
      Matrix.diagonal d * (A * Matrix.diagonal d * A) := by
    simp only [Matrix.mul_assoc]
  rw [h, trace_diagonal_mul_eq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal]
  ring

/-- **Step 1 of the H⁴ proof.** For diagonal `D` and `A` with zero diagonal,
`Tr (D - A)⁴ = Σ dᵢ⁴ + 4 Tr (D² A²) + 2 Tr (D A D A) - 4 Tr (D A³) + Tr A⁴`. -/
theorem trace_sub_pow4_diagonal (d : n → ℂ) (A : Matrix n n ℂ) (hA : ∀ i, A i i = 0) :
    Matrix.trace ((Matrix.diagonal d - A) * (Matrix.diagonal d - A) *
        (Matrix.diagonal d - A) * (Matrix.diagonal d - A)) =
      ∑ i, d i ^ 4
        + 4 * Matrix.trace (Matrix.diagonal d * Matrix.diagonal d * A * A)
        + 2 * Matrix.trace (Matrix.diagonal d * A * Matrix.diagonal d * A)
        - 4 * Matrix.trace (Matrix.diagonal d * A * A * A)
        + Matrix.trace (A * A * A * A) := by
  rw [trace_sub_pow4, trace_diagonal_cube_mul_zero_diag d A hA, trace_diagonal_pow_four]
  ring

/-- The same decomposition with the two middle terms written as sums over the entries of `A`. -/
theorem trace_sub_pow4_diagonal_sums (d : n → ℂ) (A : Matrix n n ℂ) (hA : ∀ i, A i i = 0) :
    Matrix.trace ((Matrix.diagonal d - A) * (Matrix.diagonal d - A) *
        (Matrix.diagonal d - A) * (Matrix.diagonal d - A)) =
      ∑ i, d i ^ 4
        + 4 * ∑ i, d i * d i * ∑ j, A i j * A j i
        + 2 * ∑ i, ∑ j, d i * d j * (A i j * A j i)
        - 4 * Matrix.trace (Matrix.diagonal d * A * A * A)
        + Matrix.trace (A * A * A * A) := by
  rw [trace_sub_pow4_diagonal d A hA, trace_diagonal_sq_mul_sq, trace_diagonal_alt_two]

end H4Decomposition

end EvgenyTheorem
