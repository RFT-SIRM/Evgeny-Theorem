import EvgenyTheorem.SimplexAxes

/-!
# The final count for `SG_d(m)` with the axes `X, Y, Z`

Section 5 of `docs/SG_SIMPLEX_H4_PROOF.md`. Cell `c` carries the axis `X, Y, Z` according to
`c % 3`. For two axes of this kind `n · m` is `1` if they are equal and `0` otherwise, so the sum
`pairSum` over a block is `-2 sin²(θ/2)` times `pairCount n`, the number of ordered pairs `(i, j)`
of cells with different axes, other than `(0, 1)` and `(1, 0)`. By `SimplexAxisPairs.shift_mod_three_ne`
the condition does not depend on where the block starts, so every block contributes the same, and

  `Tr H⁴ - Tr H_C⁴ = -8 (d+1)^(m-1) pairCount (d+1) sin²(θ/2)`

(`trace_defect_sg_xyz`), which is non-zero for `d ≥ 2` and `sin(θ/2) ≠ 0`
(`trace_defect_sg_ne_zero`).
-/

namespace EvgenyTheorem
namespace SimplexBlock

/-- The axis `X, Y, Z` by `r % 3`. -/
def unitAxis (r : Nat) : RealAxis3 :=
  if r % 3 = 0 then ⟨1, 0, 0, by norm_num⟩
  else if r % 3 = 1 then ⟨0, 1, 0, by norm_num⟩
  else ⟨0, 0, 1, by norm_num⟩

/-- Two axes of this kind have scalar product `1` if equal and `0` otherwise. -/
theorem axisDot_unitAxis (r s : Nat) :
    axisDot (unitAxis r) (unitAxis s) = if r % 3 = s % 3 then 1 else 0 := by
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;>
    simp [unitAxis, axisDot, hr, hs]

/-- The number of ordered pairs of cells with different axes, other than `(0, 1)` and `(1, 0)`. -/
def pairCount (n : Nat) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val % 3 ≠ p.2.val % 3 ∧
      ¬ ((p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0)))).card

/-- One summand of `pairSum` for the axes `X, Y, Z`. -/
theorem summand_unit (a : Nat) (θ : ℝ) {n : Nat} (i j : Fin n) :
    (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (unitAxis (a + i.val)) (unitAxis (a + j.val))))
    else 0) =
    if i.val % 3 ≠ j.val % 3 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2
    else 0 := by
  rw [axisDot_unitAxis]
  by_cases hres : i.val % 3 = j.val % 3
  · have h' : (a + i.val) % 3 = (a + j.val) % 3 := by omega
    rw [if_pos h']
    have hn : ¬ (i.val % 3 ≠ j.val % 3 ∧
        ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) := fun h => h.1 hres
    rw [if_neg hn]
    simp
  · have h' : ¬ (a + i.val) % 3 = (a + j.val) % 3 := by omega
    rw [if_neg h']
    have hij : i ≠ j := fun h => hres (by rw [h])
    by_cases hc : ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
    · rw [if_pos (And.intro hij hc), if_pos (And.intro hres hc)]
      simp
    · have hA : ¬ (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) :=
        fun h => hc h.2
      have hB : ¬ (i.val % 3 ≠ j.val % 3 ∧
          ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) := fun h => hc h.2
      rw [if_neg hA, if_neg hB]

/-- The sum over one block with the axes `X, Y, Z` starting at the cell index `a`. -/
theorem pairSum_unit (a : Nat) (θ : ℝ) (n : Nat) :
    pairSum (fun i => unitAxis (a + i)) θ n =
      (pairCount n : ℂ) * (-2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2) := by
  unfold pairSum
  have e1 : ∑ i : Fin n, ∑ j : Fin n,
      (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
        -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
          (1 - Complex.ofReal (axisDot (unitAxis (a + i.val)) (unitAxis (a + j.val))))
      else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if i.val % 3 ≠ j.val % 3 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
          -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2
        else 0) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => summand_unit a θ i j))
  rw [e1]
  have e2 : ∑ i : Fin n, ∑ j : Fin n,
      (if i.val % 3 ≠ j.val % 3 ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
        -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2
      else 0) =
      ∑ p : Fin n × Fin n,
        (if p.1.val % 3 ≠ p.2.val % 3 ∧
            ¬ ((p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0)) then
          -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2
        else 0) :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n =>
      if p.1.val % 3 ≠ p.2.val % 3 ∧
          ¬ ((p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0)) then
        -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2
      else 0)).symm
  rw [e2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  try rfl

/-- **The H⁴ defect of `SG_d(m)` with the axes `X, Y, Z`.** -/
theorem trace_defect_sg_xyz {n K : Nat} (hn : 2 ≤ n) (d : SGV n K → ℂ)
    (a : (Fin K → Fin n) → Nat) (cax : RealAxis3) (θ : ℝ) :
    ∃ ax : SGV n K → SGV n K → RealAxis3,
      Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ)))) -
        Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ)))) =
        (-8 : ℂ) * ((n ^ K : ℕ) : ℂ) * (pairCount n : ℂ) *
          (Complex.ofReal (Real.sin (θ / 2))) ^ 2 := by
  obtain ⟨ax, h⟩ := trace_defect_sg_exists hn d (fun b i => unitAxis (a b + i)) cax θ
  refine ⟨ax, h.trans ?_⟩
  have e : ∑ b : Fin K → Fin n, pairSum (fun i => unitAxis (a b + i)) θ n =
      ∑ _b : Fin K → Fin n, ((pairCount n : ℂ) * (-2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2)) :=
    Finset.sum_congr rfl (fun b _ => pairSum_unit (a b) θ n)
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

/-- There are admissible pairs of cells with different axes as soon as there are three cells. -/
theorem pairCount_pos {n : Nat} (hn : 3 ≤ n) : 0 < pairCount n := by
  unfold pairCount
  rw [Finset.card_pos]
  refine ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), ?_⟩
  simp

/-- **The defect does not vanish.** For `d ≥ 2` (`n = d + 1 ≥ 3`) and `sin (θ/2) ≠ 0` the traces
`Tr H⁴` and `Tr H_C⁴` differ. -/
theorem trace_defect_sg_ne_zero {n K : Nat} (hn : 3 ≤ n) (d : SGV n K → ℂ)
    (a : (Fin K → Fin n) → Nat) (cax : RealAxis3) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    ∃ ax : SGV n K → SGV n K → RealAxis3,
      Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ)))) ≠
        Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ)))) := by
  obtain ⟨ax, h⟩ := trace_defect_sg_xyz (by omega : 2 ≤ n) d a cax θ
  refine ⟨ax, ?_⟩
  intro heq
  have h0 := sub_eq_zero.mpr heq
  rw [h] at h0
  have hK : ((n ^ K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
  have hp : (pairCount n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pairCount_pos hn).ne'
  have hsin : (Complex.ofReal (Real.sin (θ / 2))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hs)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hK) hp) hsin h0

/-- **The H⁴ defect for every axis function that puts `X, Y, Z` on the designated edges.**
The hypothesis `hax` states the choice of axes; such functions exist (`Decomp.exists_ax`). -/
theorem trace_defect_sg_xyz_of_axes {n K : Nat} (hn : 2 ≤ n) (d : SGV n K → ℂ)
    (a : (Fin K → Fin n) → Nat) (ax : SGV n K → SGV n K → RealAxis3)
    (hax : ∀ b u v, des u v →
      ax ((sgDecomp n K).φ b u) ((sgDecomp n K).φ b v) =
        blockAx (fun i => unitAxis (a b + i)) u v)
    (cax : RealAxis3) (θ : ℝ) :
      Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ)))) -
        Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ)))) =
        (-8 : ℂ) * ((n ^ K : ℕ) : ℂ) * (pairCount n : ℂ) *
          (Complex.ofReal (Real.sin (θ / 2))) ^ 2 := by
  refine (trace_defect_sg hn d (fun b i => unitAxis (a b + i)) ax hax cax θ).trans ?_
  have e : ∑ b : Fin K → Fin n, pairSum (fun i => unitAxis (a b + i)) θ n =
      ∑ _b : Fin K → Fin n, ((pairCount n : ℂ) * (-2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2)) :=
    Finset.sum_congr rfl (fun b _ => pairSum_unit (a b) θ n)
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

/-- **Non-vanishing with the axis condition stated.** For `d ≥ 2` (`n = d + 1 ≥ 3`) and `sin (θ/2) ≠ 0` the traces
`Tr H⁴` and `Tr H_C⁴` differ. -/
theorem trace_defect_sg_ne_zero_of_axes {n K : Nat} (hn : 3 ≤ n) (d : SGV n K → ℂ)
    (a : (Fin K → Fin n) → Nat) (ax : SGV n K → SGV n K → RealAxis3)
    (hax : ∀ b u v, des u v →
      ax ((sgDecomp n K).φ b u) ((sgDecomp n K).φ b v) =
        blockAx (fun i => unitAxis (a b + i)) u v)
    (cax : RealAxis3) (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
      Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (axisRot ax θ)))) ≠
        Matrix.trace ((blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ))) *
          (blockDiag d - blockOp (modelBlock (sgDecomp n K).adjW (sgDecomp n K).desW
            (constRot cax θ)))) := by
  have h := trace_defect_sg_xyz_of_axes (by omega : 2 ≤ n) d a ax hax cax θ
  intro heq
  have h0 := sub_eq_zero.mpr heq
  rw [h] at h0
  have hK : ((n ^ K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
  have hp : (pairCount n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pairCount_pos hn).ne'
  have hsin : (Complex.ofReal (Real.sin (θ / 2))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hs)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hK) hp) hsin h0

end SimplexBlock
end EvgenyTheorem
