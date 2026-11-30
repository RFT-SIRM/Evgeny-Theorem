import EvgenyTheorem.Operator
import EvgenyTheorem.GeneralAxes

namespace EvgenyTheorem

open Complex Matrix

/-- The positive X direction as a real unit axis. -/
def realAxisX : RealAxis3 :=
  ⟨1, 0, 0, by norm_num⟩

/-- The positive Y direction as a real unit axis. -/
def realAxisY : RealAxis3 :=
  ⟨0, 1, 0, by norm_num⟩

/-- The positive Z direction as a real unit axis. -/
def realAxisZ : RealAxis3 :=
  ⟨0, 0, 1, by norm_num⟩

/-- Embedding of the three original discrete axes into the unit sphere. -/
def realAxisOfAxis : Axis → RealAxis3
  | 0 => realAxisX
  | 1 => realAxisY
  | 2 => realAxisZ

/-- The continuous-axis Pauli matrix restricts to the original Pauli matrices. -/
theorem realAxisPauli_ofAxis (a : Axis) :
    realAxisPauli (realAxisOfAxis a) = axisPauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [realAxisOfAxis, realAxisX, realAxisY, realAxisZ,
      realAxisPauli, axisPauli, pauliX, pauliY, pauliZ]

/-- The continuous-axis rotation extends each of the original three rotations. -/
theorem realAxisRotation_ofAxis (a : Axis) (θ : ℝ) :
    realAxisRotation (realAxisOfAxis a) θ = axisRotation a θ := by
  change su2Rotation (realAxisPauli (realAxisOfAxis a)) θ =
    su2Rotation (axisPauli a) θ
  rw [realAxisPauli_ofAxis]

/-- One-flux-edge unitary with an arbitrary real unit axis assigned to each
flux-edge index. The canonical flux-edge list and its indexing are unchanged. -/
noncomputable def realAxisEdgeUnitary
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → RealAxis3)
    (e : Point × Point) : Matrix C2 C2 ℂ :=
  if e ∈ fluxEdges m then
    realAxisRotation (axisOfIndex (fluxIndex m e)) θ
  else
    (1 : Matrix C2 C2 ℂ)

/-- Every generalized one-edge matrix is unitary, including non-flux edges. -/
theorem realAxisEdgeUnitary_unitary
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → RealAxis3)
    (e : Point × Point) :
    realAxisEdgeUnitary m θ axisOfIndex e *
      Matrix.conjTranspose (realAxisEdgeUnitary m θ axisOfIndex e) = 1 := by
  unfold realAxisEdgeUnitary
  split_ifs
  · exact realAxisRotation_unitary _ _
  · simp

/-- Under the X/Y/Z embedding, the generalized edge unitary is exactly
the existing discrete-axis edge unitary. -/
theorem realAxisEdgeUnitary_ofAxis
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → Axis)
    (e : Point × Point) :
    realAxisEdgeUnitary m θ (fun i => realAxisOfAxis (axisOfIndex i)) e =
      edgeUnitaryWithAxis m θ axisOfIndex e := by
  unfold realAxisEdgeUnitary edgeUnitaryWithAxis
  split_ifs
  · rw [realAxisRotation_ofAxis]
  · rfl

/-- General-axis connection operator.

Its diagonal degree terms, adjacency relation, canonical endpoint pair,
and vertex-index orientation convention are copied from the existing
`connectionOperatorWithAxis`. Only the edge rotation family is generalized. -/
noncomputable def realAxisConnectionOperator
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → RealAxis3) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ := by
  classical
  letI : Finite (Vertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Vertex m) := Fintype.ofFinite (Vertex m)
  exact fun u v =>
    if u.1 = v.1 then
      if u.2 = v.2 then
        Complex.ofReal (degree m u.1)
      else
        0
    else if Adj u.1 v.1 then
      let pu : Point := (u.1.1.1, u.1.1.2)
      let pv : Point := (v.1.1.1, v.1.1.2)
      let e : Point × Point := if pu ≤ pv then (pu, pv) else (pv, pu)
      let U := realAxisEdgeUnitary m θ axisOfIndex e
      if vIdx m pu ≤ vIdx m pv then
        -U u.2 v.2
      else
        -(Matrix.conjTranspose U) u.2 v.2
    else
      0

/-- The generalized connection operator has the same diagonal degree term. -/
theorem realAxisConnectionOperator_diagonal
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → RealAxis3)
    (u : HilbertIndex m) :
    realAxisConnectionOperator m θ axisOfIndex u u =
      Complex.ofReal (degree m u.1) := by
  classical
  simp [realAxisConnectionOperator]

/-- At zero angle the generalized connection operator is independent
of the assigned real unit axes. -/
theorem realAxisConnectionOperator_zero_eq
    (m : ℕ) (a b : ℕ → RealAxis3) :
    realAxisConnectionOperator m 0 a =
      realAxisConnectionOperator m 0 b := by
  classical
  letI : Finite (Vertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Vertex m) := Fintype.ofFinite (Vertex m)
  funext u v
  simp [realAxisConnectionOperator, realAxisEdgeUnitary,
    realAxisRotation, su2Rotation]

/-- The generalized connection operator restricts exactly to the existing
discrete-axis connection operator under the X/Y/Z embedding. -/
theorem realAxisConnectionOperator_ofAxis
    (m : ℕ) (θ : ℝ) (axisOfIndex : ℕ → Axis) :
    realAxisConnectionOperator m θ
      (fun i => realAxisOfAxis (axisOfIndex i)) =
    connectionOperatorWithAxis m θ axisOfIndex := by
  classical
  letI : Finite (Vertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Vertex m) := Fintype.ofFinite (Vertex m)
  funext u v
  simp [realAxisConnectionOperator, connectionOperatorWithAxis,
    realAxisEdgeUnitary_ofAxis]

end EvgenyTheorem
