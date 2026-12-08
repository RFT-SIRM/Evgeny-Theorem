import EvgenyTheorem.H4Triangles

/-!
# Non-degenerate 4-walks in the model

Step 3 of `docs/SG_SIMPLEX_H4_PROOF.md`, Section 3 (4-cycles). Assume that on every non-degenerate
closed 4-walk `x → y → z → w → x` with all four edges present, no two consecutive edges are both
designated. Then the holonomy traces of the two rotation families agree on the walk unless two
*opposite* edges are designated, and in that case the other two blocks are the identity and the
walk contributes `Tr (P x y * P z w)` (resp. `Tr (P y z * P w x)`) in place of the four-fold trace.
Together with `trace_defect_H4_model_no_triangles` this reduces the H⁴ defect to a sum over the
pairs of opposite designated edges.
-/

namespace EvgenyTheorem

open Matrix

section H4FourWalks

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

instance isDesEdge_decidable (des : V → V → Prop) [DecidableRel des] (x y : V) :
    Decidable (IsDesEdge des x y) :=
  inferInstanceAs (Decidable (des x y ∨ des y x))

variable (adj des : V → V → Prop) [DecidableRel adj] [DecidableRel des]
  (rot rot' : V → V → Matrix c c ℂ)

/-- A designated edge is an edge. -/
theorem adj_of_IsDesEdge (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y) {p q : V} (h : IsDesEdge des p q) : adj p q :=
  Or.elim h (hdes_adj p q) (fun h' => hsymm q p (hdes_adj q p h'))

/-- **Local classification of a non-degenerate 4-walk.** -/
theorem trace_four_walk_defect (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (htr : ∀ x y, des x y → Matrix.trace (rot x y) = Matrix.trace (rot' x y))
    (hq : ∀ x y z w, adj x y → adj y z → adj z w → adj w x → x ≠ z → y ≠ w →
      ¬ (IsDesEdge des x y ∧ IsDesEdge des y z) ∧ ¬ (IsDesEdge des y z ∧ IsDesEdge des z w) ∧
      ¬ (IsDesEdge des z w ∧ IsDesEdge des w x) ∧ ¬ (IsDesEdge des w x ∧ IsDesEdge des x y))
    (x y z w : V) (hxz : x ≠ z) (hyw : y ≠ w) :
    Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
        modelBlock adj des rot z w * modelBlock adj des rot w x) -
      Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
        modelBlock adj des rot' z w * modelBlock adj des rot' w x) =
      if adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w then
        (Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot z w) -
          Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' z w))
      else if adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x then
        (Matrix.trace (modelBlock adj des rot y z * modelBlock adj des rot w x) -
          Matrix.trace (modelBlock adj des rot' y z * modelBlock adj des rot' w x))
      else 0 := by
  have one : ∀ (r : V → V → Matrix c c ℂ) (p q : V), adj p q → ¬ IsDesEdge des p q →
      modelBlock adj des r p q = 1 :=
    fun r p q h n => modelBlock_eq_one_of_not_IsDesEdge adj des r h n
  by_cases hA : adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w
  · rw [if_pos hA]
    obtain ⟨h2, h4, a1, a3⟩ := hA
    have h1 : adj x y := adj_of_IsDesEdge adj des hsymm hdes_adj a1
    have h3 : adj z w := adj_of_IsDesEdge adj des hsymm hdes_adj a3
    obtain ⟨q1, q2, q3, q4⟩ := hq x y z w h1 h2 h3 h4 hxz hyw
    have n2 : ¬ IsDesEdge des y z := fun a2 => q1 ⟨a1, a2⟩
    have n4 : ¬ IsDesEdge des w x := fun a4 => q4 ⟨a4, a1⟩
    rw [one rot y z h2 n2, one rot w x h4 n4, one rot' y z h2 n2, one rot' w x h4 n4]
    simp only [Matrix.mul_one, Matrix.one_mul]
  by_cases hB : adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x
  · rw [if_neg hA, if_pos hB]
    obtain ⟨h1, h3, a2, a4⟩ := hB
    have h2 : adj y z := adj_of_IsDesEdge adj des hsymm hdes_adj a2
    have h4 : adj w x := adj_of_IsDesEdge adj des hsymm hdes_adj a4
    obtain ⟨q1, q2, q3, q4⟩ := hq x y z w h1 h2 h3 h4 hxz hyw
    have n1 : ¬ IsDesEdge des x y := fun a1 => q1 ⟨a1, a2⟩
    have n3 : ¬ IsDesEdge des z w := fun a3 => q2 ⟨a2, a3⟩
    rw [one rot x y h1 n1, one rot z w h3 n3, one rot' x y h1 n1, one rot' z w h3 n3]
    simp only [Matrix.mul_one, Matrix.one_mul]
  rw [if_neg hA, if_neg hB, sub_eq_zero]
  by_cases h1 : adj x y
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h1,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h1]
  by_cases h2 : adj y z
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h2,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h2]
  by_cases h3 : adj z w
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h3,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h3]
  by_cases h4 : adj w x
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h4,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h4]
  obtain ⟨q1, q2, q3, q4⟩ := hq x y z w h1 h2 h3 h4 hxz hyw
  have o13 : ¬ (IsDesEdge des x y ∧ IsDesEdge des z w) := fun h => hA ⟨h2, h4, h.1, h.2⟩
  have o24 : ¬ (IsDesEdge des y z ∧ IsDesEdge des w x) := fun h => hB ⟨h1, h3, h.1, h.2⟩
  by_cases a1 : IsDesEdge des x y
  · have n2 : ¬ IsDesEdge des y z := fun a2 => q1 ⟨a1, a2⟩
    have n3 : ¬ IsDesEdge des z w := fun a3 => o13 ⟨a1, a3⟩
    have n4 : ¬ IsDesEdge des w x := fun a4 => q4 ⟨a4, a1⟩
    rw [one rot y z h2 n2, one rot z w h3 n3, one rot w x h4 n4,
      one rot' y z h2 n2, one rot' z w h3 n3, one rot' w x h4 n4]
    simp only [Matrix.mul_one, Matrix.one_mul]
    exact trace_modelBlock_eq adj des rot rot' htr a1
  · by_cases a2 : IsDesEdge des y z
    · have n3 : ¬ IsDesEdge des z w := fun a3 => q2 ⟨a2, a3⟩
      have n4 : ¬ IsDesEdge des w x := fun a4 => o24 ⟨a2, a4⟩
      rw [one rot x y h1 a1, one rot z w h3 n3, one rot w x h4 n4,
        one rot' x y h1 a1, one rot' z w h3 n3, one rot' w x h4 n4]
      simp only [Matrix.mul_one, Matrix.one_mul]
      exact trace_modelBlock_eq adj des rot rot' htr a2
    · by_cases a3 : IsDesEdge des z w
      · have n4 : ¬ IsDesEdge des w x := fun a4 => q3 ⟨a3, a4⟩
        rw [one rot x y h1 a1, one rot y z h2 a2, one rot w x h4 n4,
          one rot' x y h1 a1, one rot' y z h2 a2, one rot' w x h4 n4]
        simp only [Matrix.mul_one, Matrix.one_mul]
        exact trace_modelBlock_eq adj des rot rot' htr a3
      · by_cases a4 : IsDesEdge des w x
        · rw [one rot x y h1 a1, one rot y z h2 a2, one rot z w h3 a3,
            one rot' x y h1 a1, one rot' y z h2 a2, one rot' z w h3 a3]
          simp only [Matrix.mul_one, Matrix.one_mul]
          exact trace_modelBlock_eq adj des rot rot' htr a4
        · rw [one rot x y h1 a1, one rot y z h2 a2, one rot z w h3 a3, one rot w x h4 a4,
            one rot' x y h1 a1, one rot' y z h2 a2, one rot' z w h3 a3, one rot' w x h4 a4]

/-- **The H⁴ defect as a sum over non-degenerate 4-walks with two opposite designated edges.**
Under the graph conditions of `trace_defect_H4_model_no_triangles` and `trace_four_walk_defect`. -/
theorem trace_defect_H4_model_opposite (d : V → ℂ)
    (hirr : ∀ x, ¬ adj x x)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (hasymm : ∀ x y, des x y → ¬ des y x)
    (hrot : ∀ x y, des x y → rot x y * (rot x y)ᴴ = 1)
    (hrot' : ∀ x y, des x y → rot' x y * (rot' x y)ᴴ = 1)
    (htr : ∀ x y, des x y → Matrix.trace (rot x y) = Matrix.trace (rot' x y))
    (htri : ∀ x y z, adj x y → adj y z → adj z x →
      ¬ ((IsDesEdge des x y ∧ IsDesEdge des y z) ∨ (IsDesEdge des y z ∧ IsDesEdge des z x) ∨
        (IsDesEdge des z x ∧ IsDesEdge des x y)))
    (hq : ∀ x y z w, adj x y → adj y z → adj z w → adj w x → x ≠ z → y ≠ w →
      ¬ (IsDesEdge des x y ∧ IsDesEdge des y z) ∧ ¬ (IsDesEdge des y z ∧ IsDesEdge des z w) ∧
      ¬ (IsDesEdge des z w ∧ IsDesEdge des w x) ∧ ¬ (IsDesEdge des w x ∧ IsDesEdge des x y)) :
    Matrix.trace ((blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot))) -
      Matrix.trace ((blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot'))) =
      ∑ x, ∑ w, ∑ z, ∑ y,
        (if x ≠ z ∧ y ≠ w then
          (if adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w then
            (Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot z w) -
              Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' z w))
          else if adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x then
            (Matrix.trace (modelBlock adj des rot y z * modelBlock adj des rot w x) -
              Matrix.trace (modelBlock adj des rot' y z * modelBlock adj des rot' w x))
          else 0)
        else 0) := by
  rw [trace_defect_H4_model_no_triangles adj des rot rot' d hirr hsymm hdes_adj hasymm hrot hrot'
    htr htri]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ =>
    Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ => ?_))))
  by_cases hnd : x ≠ z ∧ y ≠ w
  · simp only [if_pos hnd]
    exact trace_four_walk_defect adj des rot rot' hsymm hdes_adj htr hq x y z w hnd.1 hnd.2
  · simp only [if_neg hnd]

end H4FourWalks

end EvgenyTheorem
