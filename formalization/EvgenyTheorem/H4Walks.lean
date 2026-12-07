import EvgenyTheorem.H4BlockTraces

/-!
# Closed walks in the block form of the H⁴ decomposition

Step 1 of `docs/SG_SIMPLEX_H4_PROOF.md`: the two remaining traces `Tr (D A³)` and `Tr A⁴` are sums
over closed walks of the holonomy traces

  Tr (D A³) = Σ_{x,y,z} dₓ Tr (U x y * U y z * U z x),
  Tr A⁴     = Σ_{x,y,z,w} Tr (U x y * U y z * U z w * U w x).

If the edge blocks are unitary (`U x y * U y x = adj x y • 1`), a walk of length 4 that backtracks
(`x₀ = x₂` or `x₁ = x₃`) has holonomy `adj • 1`, independent of the rotations.
-/

namespace EvgenyTheorem

open Matrix

section H4Walks

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

/-- The product of two block matrices is the block matrix of the block products. -/
theorem blockOp_mul (U W : V → V → Matrix c c ℂ) :
    blockOp U * blockOp W = blockOp (fun x z => ∑ y, U x y * W y z) := by
  ext ⟨x, a⟩ ⟨z, b⟩
  simp [blockOp, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem trace_blockOp (W : V → V → Matrix c c ℂ) :
    Matrix.trace (blockOp W) = ∑ x, Matrix.trace (W x x) := by
  simp [Matrix.trace, Matrix.diag, blockOp, Fintype.sum_prod_type]

/-- A diagonal factor scales the blocks of its row. -/
theorem blockDiag_mul_blockOp (d : V → ℂ) (U : V → V → Matrix c c ℂ) :
    blockDiag d * blockOp U = blockOp (fun x y => d x • U x y) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp [blockDiag, blockOp, Matrix.diagonal_mul]

/-- `Tr (D A³) = Σ_{x,z,y} dₓ Tr (U x y * U y z * U z x)`. -/
theorem trace_blockDiag_mul_cube (d : V → ℂ) (U : V → V → Matrix c c ℂ) :
    Matrix.trace (blockDiag d * blockOp U * blockOp U * blockOp U) =
      ∑ x, ∑ z, ∑ y, d x * Matrix.trace (U x y * U y z * U z x) := by
  rw [blockDiag_mul_blockOp, blockOp_mul, blockOp_mul, trace_blockOp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul]

/-- `Tr A⁴ = Σ_{x,w,z,y} Tr (U x y * U y z * U z w * U w x)`. -/
theorem trace_blockOp_pow_four (U : V → V → Matrix c c ℂ) :
    Matrix.trace (blockOp U * blockOp U * blockOp U * blockOp U) =
      ∑ x, ∑ w, ∑ z, ∑ y, Matrix.trace (U x y * U y z * U z w * U w x) := by
  rw [blockOp_mul, blockOp_mul, blockOp_mul, trace_blockOp]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Finset.sum_mul, Matrix.trace_sum]

/-- Holonomy of a walk `x → y → x → w → x` that backtracks at the second vertex. -/
theorem holonomy4_backtrack_first (U : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) (x y w : V) :
    U x y * U y x * U x w * U w x = (adj x y * adj x w) • (1 : Matrix c c ℂ) := by
  have h : U x y * U y x * U x w * U w x = (U x y * U y x) * (U x w * U w x) := by
    simp only [Matrix.mul_assoc]
  rw [h, hU x y, hU x w]
  first
    | (rw [smul_mul_assoc, Matrix.one_mul, smul_smul]; done)
    | (simp [smul_smul]; done)
    | (simp [smul_smul, mul_comm]; done)

/-- Holonomy of a walk `x → y → z → y → x` that backtracks at the third vertex. -/
theorem holonomy4_backtrack_second (U : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) (x y z : V) :
    U x y * U y z * U z y * U y x = (adj y z * adj x y) • (1 : Matrix c c ℂ) := by
  have h : U x y * U y z * U z y * U y x = U x y * (U y z * U z y) * U y x := by
    simp only [Matrix.mul_assoc]
  rw [h, hU y z]
  simp [hU x y, smul_smul]

/-- Trace of the holonomy of a backtracking walk. -/
theorem trace_holonomy4_backtrack_first (U : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) (x y w : V) :
    Matrix.trace (U x y * U y x * U x w * U w x) =
      (Fintype.card c : ℂ) * (adj x y * adj x w) := by
  rw [holonomy4_backtrack_first U adj hU, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

/-- Trace of the holonomy of a backtracking walk. -/
theorem trace_holonomy4_backtrack_second (U : V → V → Matrix c c ℂ) (adj : V → V → ℂ)
    (hU : ∀ x y, U x y * U y x = adj x y • (1 : Matrix c c ℂ)) (x y z : V) :
    Matrix.trace (U x y * U y z * U z y * U y x) =
      (Fintype.card c : ℂ) * (adj y z * adj x y) := by
  rw [holonomy4_backtrack_second U adj hU, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

end H4Walks

end EvgenyTheorem
