import EvgenyTheorem.H4Defect

/-!
# The rotated edge blocks of the simplex graphs, abstractly

The edge blocks used in `docs/SG_SIMPLEX_H4_PROOF.md`: on a designated directed edge `x → y` the
block is the rotation `rot x y`, on the reverse direction its adjoint, on every other edge the
identity, and `0` on non-edges. This file shows that such blocks satisfy the two hypotheses of
`trace_defect_H4`: they are unitary on edges and have zero diagonal. No graph structure beyond
"designated edges are edges, are not designated in both directions, and `adj` is a simple graph"
is used.
-/

namespace EvgenyTheorem

open Matrix

section H4Model

variable {V c : Type*} [Fintype V] [DecidableEq V] [Fintype c] [DecidableEq c]

/-- The edge block between `x` and `y`: `rot x y` on a designated edge `x → y`, its adjoint on the
reverse direction, the identity on any other edge, and `0` when `x`, `y` are not adjacent. -/
def modelBlock (adj des : V → V → Prop) [DecidableRel adj] [DecidableRel des]
    (rot : V → V → Matrix c c ℂ) (x y : V) : Matrix c c ℂ :=
  if des x y then rot x y
  else if des y x then (rot y x)ᴴ
  else if adj x y then 1 else 0

variable (adj des : V → V → Prop) [DecidableRel adj] [DecidableRel des]
  (rot : V → V → Matrix c c ℂ)

/-- Opposite edge blocks multiply to `adj • 1`. -/
theorem modelBlock_mul_swap
    (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (hasymm : ∀ x y, des x y → ¬ des y x)
    (hrot : ∀ x y, des x y → rot x y * (rot x y)ᴴ = 1) (x y : V) :
    modelBlock adj des rot x y * modelBlock adj des rot y x =
      (if adj x y then (1 : ℂ) else 0) • (1 : Matrix c c ℂ) := by
  by_cases hxy : des x y
  · have hyx : ¬ des y x := hasymm x y hxy
    have ha : adj x y := hdes_adj x y hxy
    have h1 := hrot x y hxy
    simp [modelBlock, hxy, hyx, ha, h1]
  · by_cases hyx : des y x
    · have ha : adj x y := hsymm y x (hdes_adj y x hyx)
      have h0 := hrot y x hyx
      have h1 : (rot y x)ᴴ * rot y x = 1 := by
        first
          | exact Matrix.mul_eq_one_comm.mp h0
          | exact mul_eq_one_comm.mp h0
      simp [modelBlock, hxy, hyx, ha, h1]
    · by_cases ha : adj x y
      · have ha' : adj y x := hsymm x y ha
        simp [modelBlock, hxy, hyx, ha, ha']
      · have ha' : ¬ adj y x := fun h => ha (hsymm y x h)
        simp [modelBlock, hxy, hyx, ha, ha']

/-- The diagonal blocks vanish. -/
theorem modelBlock_diag (hirr : ∀ x, ¬ adj x x)
    (hdes_adj : ∀ x y, des x y → adj x y) (x : V) :
    modelBlock adj des rot x x = 0 := by
  have hd : ¬ des x x := fun h => hirr x (hdes_adj x x h)
  simp [modelBlock, hd, hirr x]

/-- **The H⁴ defect of two rotation families on the same designated edges.** -/
theorem trace_defect_H4_model (d : V → ℂ) (rot' : V → V → Matrix c c ℂ)
    (hirr : ∀ x, ¬ adj x x)
    (hsymm : ∀ x y, adj x y → adj y x)
    (hdes_adj : ∀ x y, des x y → adj x y)
    (hasymm : ∀ x y, des x y → ¬ des y x)
    (hrot : ∀ x y, des x y → rot x y * (rot x y)ᴴ = 1)
    (hrot' : ∀ x y, des x y → rot' x y * (rot' x y)ᴴ = 1) :
    Matrix.trace ((blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot)) *
        (blockDiag d - blockOp (modelBlock adj des rot))) -
      Matrix.trace ((blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot')) *
        (blockDiag d - blockOp (modelBlock adj des rot'))) =
      -4 * ∑ x, ∑ z, ∑ y, d x *
          (Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
              modelBlock adj des rot z x) -
            Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
              modelBlock adj des rot' z x))
        + ∑ x, ∑ w, ∑ z, ∑ y,
            (if x ≠ z ∧ y ≠ w then
              (Matrix.trace (modelBlock adj des rot x y * modelBlock adj des rot y z *
                  modelBlock adj des rot z w * modelBlock adj des rot w x) -
                Matrix.trace (modelBlock adj des rot' x y * modelBlock adj des rot' y z *
                  modelBlock adj des rot' z w * modelBlock adj des rot' w x))
            else 0) :=
  trace_defect_H4 d (modelBlock adj des rot) (modelBlock adj des rot')
    (fun x y => if adj x y then (1 : ℂ) else 0)
    (modelBlock_mul_swap adj des rot hsymm hdes_adj hasymm hrot)
    (modelBlock_mul_swap adj des rot' hsymm hdes_adj hasymm hrot')
    (modelBlock_diag adj des rot hirr hdes_adj)
    (modelBlock_diag adj des rot' hirr hdes_adj)

end H4Model

end EvgenyTheorem
