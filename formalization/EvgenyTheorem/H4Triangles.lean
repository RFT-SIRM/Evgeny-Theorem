import EvgenyTheorem.H4Model

/-!
# Triangle terms vanish in the model

Step 2 of `docs/SG_SIMPLEX_H4_PROOF.md`, Section 3 (triangles). In the model of `H4Model.lean`, if
no triangle has two designated edges and the rotations of the two families have the same trace on
every designated edge (`Tr (rot x y) = Tr (rot' x y)`, true for a rotation about any axis), then the
holonomy traces of all closed walks of length 3 agree, so the first sum of
`trace_defect_H4_model` vanishes.
-/

namespace EvgenyTheorem

open Matrix

section H4Triangles

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

/-- An edge is designated in one of its two directions. -/
def IsDesEdge (des : V → V → Prop) (x y : V) : Prop := des x y ∨ des y x

variable (adj des : V → V → Prop) [DecidableRel adj] [DecidableRel des]
  (rot rot' : V → V → Matrix c c ℂ)

/-- The block of a non-adjacent pair is zero. -/
theorem modelBlock_eq_zero (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y) {p q : V} (h : ¬ adj p q) :
    modelBlock adj des rot p q = 0 := by
  have h1 : ¬ des p q := fun hd => h (hdes_adj p q hd)
  have h2 : ¬ des q p := fun hd => h (hsymm q p (hdes_adj q p hd))
  simp [modelBlock, h1, h2, h]

/-- The block of an adjacent pair with no designated direction is the identity. -/
theorem modelBlock_eq_one_of_not_IsDesEdge {p q : V} (h : adj p q) (n : ¬ IsDesEdge des p q) :
    modelBlock adj des rot p q = 1 := by
  have h1 : ¬ des p q := fun hd => n (Or.inl hd)
  have h2 : ¬ des q p := fun hd => n (Or.inr hd)
  simp [modelBlock, h1, h2, h]

/-- The traces of the two blocks agree on a designated edge. -/
theorem trace_modelBlock_eq
    (htr : ∀ x y, des x y → Matrix.trace (rot x y) = Matrix.trace (rot' x y))
    {p q : V} (h : IsDesEdge des p q) :
    Matrix.trace (modelBlock adj des rot p q) = Matrix.trace (modelBlock adj des rot' p q) := by
  by_cases hpq : des p q
  · have e : modelBlock adj des rot p q = rot p q := by simp [modelBlock, hpq]
    have e' : modelBlock adj des rot' p q = rot' p q := by simp [modelBlock, hpq]
    rw [e, e']
    exact htr p q hpq
  · have hqp : des q p := Or.resolve_left h hpq
    have e : modelBlock adj des rot p q = (rot q p)ᴴ := by simp [modelBlock, hpq, hqp]
    have e' : modelBlock adj des rot' p q = (rot' q p)ᴴ := by simp [modelBlock, hpq, hqp]
    rw [e, e', Matrix.trace_conjTranspose, Matrix.trace_conjTranspose, htr q p hqp]

/-- If a triangle has at most one designated edge, the holonomy traces of the two families agree. -/
theorem trace_triangle_eq (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (htr : ∀ x y, des x y → Matrix.trace (rot x y) = Matrix.trace (rot' x y))
    (x y z : V)
    (htri : adj x y → adj y z → adj z x →
      ¬ ((IsDesEdge des x y ∧ IsDesEdge des y z) ∨ (IsDesEdge des y z ∧ IsDesEdge des z x) ∨ (IsDesEdge des z x ∧ IsDesEdge des x y))) :
    Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
        modelBlock adj des rot z x) =
      Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
        modelBlock adj des rot' z x) := by
  by_cases h1 : adj x y
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h1,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h1]
  by_cases h2 : adj y z
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h2,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h2]
  by_cases h3 : adj z x
  swap
  · simp [modelBlock_eq_zero adj des rot hsymm hdes_adj h3,
      modelBlock_eq_zero adj des rot' hsymm hdes_adj h3]
  by_cases a1 : IsDesEdge des x y
  · by_cases a2 : IsDesEdge des y z
    · exact (htri h1 h2 h3 (Or.inl ⟨a1, a2⟩)).elim
    · by_cases a3 : IsDesEdge des z x
      · exact (htri h1 h2 h3 (Or.inr (Or.inr ⟨a3, a1⟩))).elim
      · rw [modelBlock_eq_one_of_not_IsDesEdge adj des rot h2 a2,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot h3 a3,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h2 a2,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h3 a3]
        simp only [Matrix.mul_one, Matrix.one_mul]
        exact trace_modelBlock_eq adj des rot rot' htr a1
  · by_cases a2 : IsDesEdge des y z
    · by_cases a3 : IsDesEdge des z x
      · exact (htri h1 h2 h3 (Or.inr (Or.inl ⟨a2, a3⟩))).elim
      · rw [modelBlock_eq_one_of_not_IsDesEdge adj des rot h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot h3 a3,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h3 a3]
        simp only [Matrix.mul_one, Matrix.one_mul]
        exact trace_modelBlock_eq adj des rot rot' htr a2
    · by_cases a3 : IsDesEdge des z x
      · rw [modelBlock_eq_one_of_not_IsDesEdge adj des rot h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot h2 a2,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h2 a2]
        simp only [Matrix.mul_one, Matrix.one_mul]
        exact trace_modelBlock_eq adj des rot rot' htr a3
      · rw [modelBlock_eq_one_of_not_IsDesEdge adj des rot h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot h2 a2,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot h3 a3,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h1 a1,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h2 a2,
          modelBlock_eq_one_of_not_IsDesEdge adj des rot' h3 a3]

/-- **The H⁴ defect is a sum over non-degenerate 4-walks only**, when no triangle has two
designated edges and the rotations have equal traces. -/
theorem trace_defect_H4_model_no_triangles (d : V → ℂ)
    (hirr : ∀ x, ¬ adj x x)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (hasymm : ∀ x y, des x y → ¬ des y x)
    (hrot : ∀ x y, des x y → rot x y * (rot x y)ᴴ = 1)
    (hrot' : ∀ x y, des x y → rot' x y * (rot' x y)ᴴ = 1)
    (htr : ∀ x y, des x y → Matrix.trace (rot x y) = Matrix.trace (rot' x y))
    (htri : ∀ x y z, adj x y → adj y z → adj z x →
      ¬ ((IsDesEdge des x y ∧ IsDesEdge des y z) ∨ (IsDesEdge des y z ∧ IsDesEdge des z x) ∨ (IsDesEdge des z x ∧ IsDesEdge des x y))) :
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
          (Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
              modelBlock adj des rot z w * modelBlock adj des rot w x) -
            Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
              modelBlock adj des rot' z w * modelBlock adj des rot' w x))
        else 0) := by
  have hz : ∀ x y z : V,
      Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
          modelBlock adj des rot z x) -
        Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
          modelBlock adj des rot' z x) = 0 := fun x y z =>
    sub_eq_zero.mpr (trace_triangle_eq adj des rot rot' hsymm hdes_adj htr x y z (htri x y z))
  rw [trace_defect_H4_model adj des rot d rot' hirr hsymm hdes_adj hasymm hrot hrot']
  simp [hz]

end H4Triangles

end EvgenyTheorem
