import EvgenyTheorem.CornerFaces
import EvgenyTheorem.GeneralAxesOperator
import EvgenyTheorem.TraceExpand

namespace EvgenyTheorem

/-- The oriented sides of a face, in cyclic order 0 -> 1 -> 2 -> 0. -/
def realAxisFaceSideEdge (f : Face) (side : Fin 3) :
    Point × Point :=
  if side = (0 : Fin 3) then
    (f.1, f.2.1)
  else if side = (1 : Fin 3) then
    (f.2.1, f.2.2)
  else
    (f.2.2, f.1)

/-- Every oriented side of an elementary face is an edge of SG(m). -/
theorem realAxisFaceSideEdge_adjacent
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    EdgeB m
      (realAxisFaceSideEdge f side).1.1
      (realAxisFaceSideEdge f side).1.2
      (realAxisFaceSideEdge f side).2.1
      (realAxisFaceSideEdge f side).2.2 = true := by
  obtain ⟨h01, h02, h12⟩ := face_adj m f hf
  fin_cases side
  · simpa [realAxisFaceSideEdge] using h01
  · simpa [realAxisFaceSideEdge] using h12
  · have h20 :
        EdgeB m f.2.2.1 f.2.2.2 f.1.1 f.1.2 = true :=
      (EdgeB_symm m f.2.2.1 f.2.2.2 f.1.1 f.1.2).trans h02
    simpa [realAxisFaceSideEdge] using h20

/-- The three oriented edge occurrences belonging to one face. -/
def realAxisFaceSideEdges (f : Face) : List (Point × Point) :=
  [realAxisFaceSideEdge f 0,
   realAxisFaceSideEdge f 1,
   realAxisFaceSideEdge f 2]

theorem realAxisFaceSideEdges_length (f : Face) :
    (realAxisFaceSideEdges f).length = 3 := by
  simp [realAxisFaceSideEdges]

/-- All three sides of every face are valid graph edges. -/
theorem realAxisFaceSideEdges_adjacent
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) :
    ∀ e ∈ realAxisFaceSideEdges f,
      EdgeB m e.1.1 e.1.2 e.2.1 e.2.2 = true := by
  intro e he
  simp [realAxisFaceSideEdges] at he
  rcases he with rfl | rfl | rfl
  · exact realAxisFaceSideEdge_adjacent m f hf 0
  · exact realAxisFaceSideEdge_adjacent m f hf 1
  · exact realAxisFaceSideEdge_adjacent m f hf 2

/-- The multiedge inventory: each face contributes all three directed sides.
Occurrences are retained with their face-cycle orientation. -/
def realAxisAllFaceSideEdges (m : ℕ) : List (Point × Point) :=
  (facesExact m).flatMap realAxisFaceSideEdges

/-- Flattening all face-side occurrences gives exactly three entries per face. -/
theorem realAxisFaceSideEdges_flatMap_length (l : List Face) :
    (l.flatMap realAxisFaceSideEdges).length = 3 * l.length := by
  induction l with
  | nil =>
      simp
  | cons f fs ih =>
      simp [realAxisFaceSideEdges, ih]
      omega

/-- There are exactly 3^(m+1) oriented face-side occurrences at level m. -/
theorem realAxisAllFaceSideEdges_length (m : ℕ) :
    (realAxisAllFaceSideEdges m).length = 3 ^ (m + 1) := by
  unfold realAxisAllFaceSideEdges
  rw [realAxisFaceSideEdges_flatMap_length, facesExact_length, pow_succ]
  ring

/-- Every occurrence in the multiedge inventory is an actual graph edge. -/
theorem realAxisAllFaceSideEdges_adjacent
    (m : ℕ) :
    ∀ e ∈ realAxisAllFaceSideEdges m,
      EdgeB m e.1.1 e.1.2 e.2.1 e.2.2 = true := by
  intro e he
  rcases List.mem_flatMap.mp he with ⟨f, hf, hside⟩
  exact realAxisFaceSideEdges_adjacent m f hf e hside

/-- A face-side transport has its own axis and angle.
This keeps the three positions in the oriented face cycle independent. -/
noncomputable def realAxisFaceSideRotation
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (side : Fin 3) : Matrix C2 C2 ℂ :=
  realAxisRotation (axisOfFaceSide f side) (angleOfSide side)

/-- Every face-side transport is unitary. -/
theorem realAxisFaceSideRotation_unitary
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (side : Fin 3) :
    realAxisFaceSideRotation angleOfSide axisOfFaceSide f side *
      Matrix.conjTranspose
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f side) = 1 := by
  exact realAxisRotation_unitary
    (axisOfFaceSide f side) (angleOfSide side)

/-- Reversing a face-side transport conjugate-transposes its SU(2) matrix. -/
theorem realAxisFaceSideRotation_reverse
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (side : Fin 3) :
    Matrix.conjTranspose
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide f side) =
    realAxisRotation (axisOfFaceSide f side) (-angleOfSide side) := by
  exact realAxisRotation_conjTranspose
    (axisOfFaceSide f side) (angleOfSide side)


/-- The geometric point underlying a spinful graph vertex. -/
def realAxisHilbertPoint {m : ℕ} (u : HilbertIndex m) : Point :=
  (u.1.1.1, u.1.1.2)

/-- Every oriented face side has distinct endpoints. -/
theorem realAxisFaceSideEdge_ne
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    (realAxisFaceSideEdge f side).1 ≠
      (realAxisFaceSideEdge f side).2 := by
  intro h
  have hadj := realAxisFaceSideEdge_adjacent m f hf side
  have hloop :
      EdgeB m
        (realAxisFaceSideEdge f side).2.1
        (realAxisFaceSideEdge f side).2.2
        (realAxisFaceSideEdge f side).2.1
        (realAxisFaceSideEdge f side).2.2 = true := by
    simpa [h] using hadj
  have hfalse :
      EdgeB m
        (realAxisFaceSideEdge f side).2.1
        (realAxisFaceSideEdge f side).2.2
        (realAxisFaceSideEdge f side).2.1
        (realAxisFaceSideEdge f side).2.2 = false :=
    EdgeB_irrefl m
      (realAxisFaceSideEdge f side).2.1
      (realAxisFaceSideEdge f side).2.2
  rw [hfalse] at hloop
  cases hloop

/-- The matrix contribution of one directed face-side occurrence.

The block from the directed tail to the head is `-U`; the reverse block
is `-Uᴴ`. Distinct face-side occurrences remain distinct summands even
when they have the same geometric endpoints. -/
noncomputable def realAxisFaceSideBlock
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (side : Fin 3) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ := by
  classical
  exact fun u v =>
    let e := realAxisFaceSideEdge f side
    let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
    if realAxisHilbertPoint u = realAxisHilbertPoint v then
      0
    else if realAxisHilbertPoint u = e.1 ∧
        realAxisHilbertPoint v = e.2 then
      -(U u.2 v.2)
    else if realAxisHilbertPoint u = e.2 ∧
        realAxisHilbertPoint v = e.1 then
      -((Matrix.conjTranspose U) u.2 v.2)
    else
      0

/-- A single directed face-side block has zero diagonal. -/
theorem realAxisFaceSideBlock_diagonal
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (side : Fin 3) (u : HilbertIndex m) :
    realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side u u = 0 := by
  simp [realAxisFaceSideBlock]

/-- The list of all directed face-side matrix contributions.
This is a list, not a set: repeated geometric edges are deliberately retained. -/
noncomputable def realAxisMultiEdgeSideBlocks
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    List (Matrix (HilbertIndex m) (HilbertIndex m) ℂ) :=
  (facesExact m).flatMap fun f =>
    [ realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 0
    , realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 1
    , realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 2 ]

/-- Number of incident face-side occurrences at a geometric vertex.
This is the degree in the occurrence multigraph; parallel occurrences count separately. -/
def realAxisMultiEdgeDegree (m : ℕ) (p : Point) : ℕ :=
  ((realAxisAllFaceSideEdges m).filter
    (fun e => decide (e.1 = p ∨ e.2 = p))).length

/-- Diagonal degree matrix of the occurrence multigraph. -/
noncomputable def realAxisMultiEdgeDiagonal
    (m : ℕ) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ := by
  classical
  exact fun u v =>
    if u = v then
      Complex.ofReal (realAxisMultiEdgeDegree m (realAxisHilbertPoint u))
    else
      0

/-- Sum of all directed face-side contributions.
If several face sides connect the same pair of vertices, all their
transport matrices are added, with their individual orientations. -/
noncomputable def realAxisMultiEdgeAdjacency
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ :=
  (realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).sum

/-- The general three-edge-per-face connection operator on the
occurrence multigraph: incidence-degree diagonal plus all directed
face-side transport contributions. -/
noncomputable def realAxisMultiEdgeOperator
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ :=
  realAxisMultiEdgeDiagonal m +
    realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide

/-- The diagonal matrix has the prescribed occurrence-degree entries. -/
theorem realAxisMultiEdgeDiagonal_apply
    (m : ℕ) (u : HilbertIndex m) :
    realAxisMultiEdgeDiagonal m u u =
      Complex.ofReal (realAxisMultiEdgeDegree m (realAxisHilbertPoint u)) := by
  simp [realAxisMultiEdgeDiagonal]


/-- The sum of all face-side contributions has zero diagonal.
This holds for arbitrary angles and arbitrary real unit axes. -/
theorem realAxisMultiEdgeAdjacency_diagonal
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (u : HilbertIndex m) :
    realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide u u = 0 := by
  classical
  have hlist : ∀ l : List Face,
      (l.flatMap (fun f =>
        [ realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 0
        , realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 1
        , realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 2
        ])).sum u u = 0 := by
    intro l
    induction l with
    | nil =>
        simp
    | cons f fs ih =>
        rw [List.flatMap_cons, List.sum_append]
        simp [realAxisFaceSideBlock_diagonal, ih]
  simpa [realAxisMultiEdgeAdjacency, realAxisMultiEdgeSideBlocks] using
    hlist (facesExact m)

/-- The diagonal of the full multiedge operator is exactly the
occurrence-multigraph degree, independently of all rotation parameters. -/
theorem realAxisMultiEdgeOperator_diagonal
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (u : HilbertIndex m) :
    realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide u u =
      Complex.ofReal
        (realAxisMultiEdgeDegree m (realAxisHilbertPoint u)) := by
  simp [realAxisMultiEdgeOperator, realAxisMultiEdgeDiagonal,
    realAxisMultiEdgeAdjacency_diagonal]

/-- The trace of the multiedge operator is the sum of its
occurrence-multigraph degrees over the spinful Hilbert space. -/
theorem realAxisMultiEdgeOperator_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide) =
    ∑ u : HilbertIndex m,
      Complex.ofReal
        (realAxisMultiEdgeDegree m (realAxisHilbertPoint u)) := by
  classical
  letI : Finite (Vertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Vertex m) := Fintype.ofFinite (Vertex m)
  letI : Finite (HilbertIndex m) := inferInstance
  letI : Fintype (HilbertIndex m) :=
    Fintype.ofFinite (HilbertIndex m)
  simp [Matrix.trace, realAxisMultiEdgeOperator_diagonal]



/-- Exact ordered trace expansion of every power of the multiedge operator.

The expansion retains the order and multiplicity of every choice between
the degree matrix and the face-side transport sum. -/
theorem realAxisMultiEdgeOperator_trace_ordered_expansion
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (p : ℕ) :
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ p) =
      ((orderedWordExpansion
          (realAxisMultiEdgeDiagonal m)
          (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide)
          p).map Matrix.trace).sum := by
  simpa only [realAxisMultiEdgeOperator] using
    (trace_orderedWordExpansion
      (realAxisMultiEdgeDiagonal m)
      (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide)
      p)

end EvgenyTheorem
