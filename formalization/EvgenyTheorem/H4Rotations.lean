import EvgenyTheorem.H4FourWalks
import EvgenyTheorem.SimplexAxisTrace

/-!
# The H⁴ defect with rotations about real axes

Step 4 of `docs/SG_SIMPLEX_H4_PROOF.md`, Section 4. Put the rotations `realAxisRotation (ax a b) θ`
on the designated edges, and the rotation about one fixed axis `cax` on every designated edge of
the control. Both families have the same trace on every edge (`2 cos (θ/2)`), so the results of
`H4Triangles.lean` and `H4FourWalks.lean` apply.

If moreover every non-degenerate 4-walk with two opposite designated edges traverses one of them
along its direction and the other against it (`horient`), the contribution of each such walk to the
defect is

  -2 sin²(θ/2) (1 - n · m),

where `n`, `m` are the axes of the two designated edges (`SimplexAxisTrace.lean`).
-/

namespace EvgenyTheorem

open Matrix

section H4Rotations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rotations about the real axes `ax a b`, all by the angle `θ`. -/
noncomputable def axisRot (ax : V → V → RealAxis3) (θ : ℝ) (a b : V) : Matrix C2 C2 ℂ :=
  realAxisRotation (ax a b) θ

/-- The control: the rotation about one fixed axis. -/
noncomputable def constRot (cax : RealAxis3) (θ : ℝ) (_a _b : V) : Matrix C2 C2 ℂ :=
  realAxisRotation cax θ

/-- The scalar product of two real axes. -/
def axisDot (n m : RealAxis3) : ℝ := n.x * m.x + n.y * m.y + n.z * m.z

/-- The axis of an edge, taken in its designated direction. -/
def desAx (des : V → V → Prop) [DecidableRel des] (ax : V → V → RealAxis3) (p q : V) :
    RealAxis3 :=
  if des p q then ax p q else ax q p

/-- The trace of a rotation about a real axis is `2 cos (θ/2)`, whatever the axis. -/
theorem trace_realAxisRotation (n : RealAxis3) (θ : ℝ) :
    Matrix.trace (realAxisRotation n θ) = 2 * Complex.ofReal (Real.cos (θ / 2)) := by
  have h0 := trace_realAxisPauli n
  rw [Matrix.trace_fin_two] at h0
  unfold realAxisRotation su2Rotation
  first
    | (simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul]
       linear_combination (-(Complex.I * Complex.ofReal (Real.sin (θ / 2)))) * h0)
    | (simp [Matrix.trace_fin_two]
       linear_combination (-(Complex.I * Complex.ofReal (Real.sin (θ / 2)))) * h0)

variable (adj des : V → V → Prop) [DecidableRel adj] [DecidableRel des]

/-- **The value of one walk.** If two opposite designated edges are traversed one along and one
against their direction, their contribution is `-2 sin²(θ/2) (1 - n · m)`. -/
theorem pair_defect_value (ax : V → V → RealAxis3) (cax : RealAxis3) (θ : ℝ)
    (hasymm : ∀ x y, des x y → ¬ des y x) {p q s t : V}
    (horient : (des p q ∧ des t s) ∨ (des q p ∧ des s t)) :
    Matrix.trace (modelBlock adj des (axisRot ax θ) p q * modelBlock adj des (axisRot ax θ) s t) -
        Matrix.trace (modelBlock adj des (constRot cax θ) p q *
          modelBlock adj des (constRot cax θ) s t) =
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (desAx des ax p q) (desAx des ax s t))) := by
  rcases horient with ⟨hpq, hts⟩ | ⟨hqp, hst⟩
  · have hst : ¬ des s t := hasymm t s hts
    have e1 : modelBlock adj des (axisRot ax θ) p q = realAxisRotation (ax p q) θ := by
      simp [modelBlock, axisRot, hpq]
    have e2 : modelBlock adj des (axisRot ax θ) s t = (realAxisRotation (ax t s) θ)ᴴ := by
      simp [modelBlock, axisRot, hst, hts]
    have e1' : modelBlock adj des (constRot cax θ) p q = realAxisRotation cax θ := by
      simp [modelBlock, constRot, hpq]
    have e2' : modelBlock adj des (constRot cax θ) s t = (realAxisRotation cax θ)ᴴ := by
      simp [modelBlock, constRot, hst, hts]
    have d1 : desAx des ax p q = ax p q := by simp [desAx, hpq]
    have d2 : desAx des ax s t = ax t s := by simp [desAx, hst]
    rw [e1, e2, e1', e2', d1, d2]
    exact realAxisRotation_pair_trace_sub_control (ax p q) (ax t s) cax θ
  · have hpq : ¬ des p q := hasymm q p hqp
    have e1 : modelBlock adj des (axisRot ax θ) p q = (realAxisRotation (ax q p) θ)ᴴ := by
      simp [modelBlock, axisRot, hpq, hqp]
    have e2 : modelBlock adj des (axisRot ax θ) s t = realAxisRotation (ax s t) θ := by
      simp [modelBlock, axisRot, hst]
    have e1' : modelBlock adj des (constRot cax θ) p q = (realAxisRotation cax θ)ᴴ := by
      simp [modelBlock, constRot, hpq, hqp]
    have e2' : modelBlock adj des (constRot cax θ) s t = realAxisRotation cax θ := by
      simp [modelBlock, constRot, hst]
    have d1 : desAx des ax p q = ax q p := by simp [desAx, hpq]
    have d2 : desAx des ax s t = ax s t := by simp [desAx, hst]
    have hd : axisDot (ax q p) (ax s t) = axisDot (ax s t) (ax q p) := by
      unfold axisDot
      ring
    rw [e1, e2, e1', e2',
      Matrix.trace_mul_comm (realAxisRotation (ax q p) θ)ᴴ (realAxisRotation (ax s t) θ),
      Matrix.trace_mul_comm (realAxisRotation cax θ)ᴴ (realAxisRotation cax θ), d1, d2, hd]
    exact realAxisRotation_pair_trace_sub_control (ax s t) (ax q p) cax θ

/-- **The H⁴ defect for rotations about real axes.** Under the graph conditions of the earlier
files and the orientation condition `horient`, the defect is the sum over non-degenerate 4-walks
with two opposite designated edges of `-2 sin²(θ/2) (1 - n · m)`. -/
theorem trace_defect_H4_rotations (d : V → ℂ) (ax : V → V → RealAxis3) (cax : RealAxis3) (θ : ℝ)
    (hirr : ∀ x, ¬ adj x x)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (hasymm : ∀ x y, des x y → ¬ des y x)
    (htri : ∀ x y z, adj x y → adj y z → adj z x →
      ¬ ((IsDesEdge des x y ∧ IsDesEdge des y z) ∨ (IsDesEdge des y z ∧ IsDesEdge des z x) ∨
        (IsDesEdge des z x ∧ IsDesEdge des x y)))
    (hq : ∀ x y z w, adj x y → adj y z → adj z w → adj w x → x ≠ z → y ≠ w →
      ¬ (IsDesEdge des x y ∧ IsDesEdge des y z) ∧ ¬ (IsDesEdge des y z ∧ IsDesEdge des z w) ∧
      ¬ (IsDesEdge des z w ∧ IsDesEdge des w x) ∧ ¬ (IsDesEdge des w x ∧ IsDesEdge des x y))
    (horient : ∀ x y z w, x ≠ z → y ≠ w → adj x y → adj y z → adj z w → adj w x →
      IsDesEdge des x y → IsDesEdge des z w → (des x y ∧ des w z) ∨ (des y x ∧ des z w)) :
    Matrix.trace ((blockDiag d - blockOp (modelBlock adj des (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot ax θ)))) -
      Matrix.trace ((blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ)))) =
      ∑ x, ∑ w, ∑ z, ∑ y,
        (if x ≠ z ∧ y ≠ w then
          (if adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w then
            -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
              (1 - Complex.ofReal (axisDot (desAx des ax x y) (desAx des ax z w)))
          else if adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x then
            -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
              (1 - Complex.ofReal (axisDot (desAx des ax y z) (desAx des ax w x)))
          else 0)
        else 0) := by
  have hrot : ∀ x y, des x y → axisRot ax θ x y * (axisRot ax θ x y)ᴴ = 1 :=
    fun x y _ => realAxisRotation_unitary (ax x y) θ
  have hrot' : ∀ x y, des x y → constRot cax θ x y * (constRot cax θ x y)ᴴ = 1 :=
    fun x y _ => realAxisRotation_unitary cax θ
  have htr : ∀ x y, des x y →
      Matrix.trace (axisRot ax θ x y) = Matrix.trace (constRot cax θ x y) := by
    intro x y _
    simp only [axisRot, constRot]
    rw [trace_realAxisRotation, trace_realAxisRotation]
  rw [trace_defect_H4_model_opposite adj des (axisRot ax θ) (constRot cax θ) d hirr hsymm
    hdes_adj hasymm hrot hrot' htr htri hq]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ =>
    Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))))
  by_cases hnd : x ≠ z ∧ y ≠ w
  · simp only [if_pos hnd]
    by_cases hA : adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w
    · simp only [if_pos hA]
      obtain ⟨h2, h4, a1, a3⟩ := hA
      exact pair_defect_value adj des ax cax θ hasymm
        (horient x y z w hnd.1 hnd.2 (adj_of_IsDesEdge adj des hsymm hdes_adj a1) h2
          (adj_of_IsDesEdge adj des hsymm hdes_adj a3) h4 a1 a3)
    · simp only [if_neg hA]
      by_cases hB : adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x
      · simp only [if_pos hB]
        obtain ⟨h1, h3, a2, a4⟩ := hB
        exact pair_defect_value adj des ax cax θ hasymm
          (horient y z w x hnd.2 (fun h => hnd.1 h.symm)
            (adj_of_IsDesEdge adj des hsymm hdes_adj a2) h3
            (adj_of_IsDesEdge adj des hsymm hdes_adj a4) h1 a2 a4)
      · simp only [if_neg hB]
  · simp only [if_neg hnd]

end H4Rotations

end EvgenyTheorem
