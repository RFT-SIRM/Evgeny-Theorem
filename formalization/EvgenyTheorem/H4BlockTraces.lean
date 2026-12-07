import EvgenyTheorem.H4Decomposition

/-!
# Block form of the two middle traces in the H⁴ decomposition

Step 1 of `docs/SG_SIMPLEX_H4_PROOF.md`, block version. Let `U x y` be the `c × c` block of `A`
between vertices `x` and `y`, and `D` the diagonal matrix with entry `d x` on every row of the
block of `x`. Then

  Tr (D² A²)  = Σₓ dₓ² Σ_y Tr (U x y * U y x),
  Tr (D A D A) = Σₓ Σ_y dₓ d_y Tr (U x y * U y x),

and if `U x y * U y x = adj x y • 1` (a unitary edge has `adj = 1`, a non-edge `adj = 0`), the traces
only count neighbours and do not depend on the rotations.
-/

namespace EvgenyTheorem

open Matrix

section H4BlockTraces

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

/-- The block matrix with blocks `U x y`. -/
def blockOp (U : V → V → Matrix c c ℂ) : Matrix (V × c) (V × c) ℂ :=
  Matrix.of fun p q => U p.1 q.1 p.2 q.2

/-- The diagonal matrix with entry `d x` on the block of `x`. -/
def blockDiag (d : V → ℂ) : Matrix (V × c) (V × c) ℂ :=
  Matrix.diagonal fun p => d p.1

theorem trace_blockOp_pair (M N : Matrix c c ℂ) :
    ∑ a, ∑ b, M a b * N b a = Matrix.trace (M * N) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- `Tr (D² A²) = Σₓ dₓ² Σ_y Tr (U x y * U y x)`. -/
theorem trace_blockDiag_sq_mul_sq (d : V → ℂ) (U : V → V → Matrix c c ℂ) :
    Matrix.trace (blockDiag d * blockDiag d * blockOp U * blockOp U) =
      ∑ x, d x * d x * ∑ y, Matrix.trace (U x y * U y x) := by
  unfold blockDiag
  rw [trace_diagonal_sq_mul_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : ∀ y, Matrix.trace (U x y * U y x) = ∑ a, ∑ b, U x y a b * U y x b a :=
    fun y => (trace_blockOp_pair _ _).symm
  simp only [h, blockOp, Matrix.of_apply, Fintype.sum_prod_type]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- `Tr (D A D A) = Σₓ Σ_y dₓ d_y Tr (U x y * U y x)`. -/
theorem trace_blockDiag_alt_two (d : V → ℂ) (U : V → V → Matrix c c ℂ) :
    Matrix.trace (blockDiag d * blockOp U * blockDiag d * blockOp U) =
      ∑ x, ∑ y, d x * d y * Matrix.trace (U x y * U y x) := by
  unfold blockDiag
  rw [trace_diagonal_alt_two, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : ∀ y, Matrix.trace (U x y * U y x) = ∑ a, ∑ b, U x y a b * U y x b a :=
    fun y => (trace_blockOp_pair _ _).symm
  simp only [h, blockOp, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [Finset.mul_sum]

/-- If every edge block is unitary (`U x y * U y x = adj x y • 1`), the trace of a pair of opposite
blocks only counts adjacency. -/
theorem trace_block_pair_of_unitary (U : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) (x y : V) :
    Matrix.trace (U x y * U y x) = (Fintype.card c : ℂ) * adj x y := by
  rw [hU x y, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

/-- `Tr (D² A²)` does not depend on the rotations: it is `|c| Σₓ dₓ² Σ_y adj x y`. -/
theorem trace_blockDiag_sq_mul_sq_of_unitary (d : V → ℂ) (U : V → V → Matrix c c ℂ)
    (adj : V → V → ℂ) (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) :
    Matrix.trace (blockDiag d * blockDiag d * blockOp U * blockOp U) =
      (Fintype.card c : ℂ) * ∑ x, d x * d x * ∑ y, adj x y := by
  rw [trace_blockDiag_sq_mul_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [trace_block_pair_of_unitary U adj hU, ← Finset.mul_sum]
  ring

/-- `Tr (D A D A)` does not depend on the rotations: `|c| Σₓ Σ_y dₓ d_y adj x y`. -/
theorem trace_blockDiag_alt_two_of_unitary (d : V → ℂ) (U : V → V → Matrix c c ℂ)
    (adj : V → V → ℂ) (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) :
    Matrix.trace (blockDiag d * blockOp U * blockDiag d * blockOp U) =
      (Fintype.card c : ℂ) * ∑ x, ∑ y, d x * d y * adj x y := by
  rw [trace_blockDiag_alt_two, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [trace_block_pair_of_unitary U adj hU]
  ring

end H4BlockTraces

end EvgenyTheorem
