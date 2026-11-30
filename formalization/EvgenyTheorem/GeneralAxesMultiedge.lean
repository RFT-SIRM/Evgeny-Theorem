import EvgenyTheorem.PointModel1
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

/-- The third vertex of every exact face is one vertical unit above its
first vertex. -/
theorem realAxisFace_third_vertex_shape
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) :
    f.1.1 = f.2.2.1 ∧ f.1.2 + 1 = f.2.2.2 := by
  induction m generalizing f with
  | zero =>
      simp [facesExact] at hf
      rcases hf with rfl
      norm_num
  | succ m ih =>
      simp [facesExact] at hf
      rcases hf with hf | hf | hf
      · rcases hf with ⟨a, b, c, d, e, f, hf, rfl⟩
        have h := ih ((a, b), (c, d), (e, f)) hf
        simp [shiftFace, shiftPoint] at h ⊢
        constructor <;> omega
      · rcases hf with ⟨a, b, c, d, e, f, hf, rfl⟩
        have h := ih ((a, b), (c, d), (e, f)) hf
        simp [shiftFace, shiftPoint] at h ⊢
        constructor <;> omega
      · rcases hf with ⟨a, b, c, d, e, f, hf, rfl⟩
        have h := ih ((a, b), (c, d), (e, f)) hf
        simp [shiftFace, shiftPoint] at h ⊢
        constructor <;> omega

/-- Every exact face is the elementary upward unit triangle based at its
first vertex. -/
theorem realAxisFace_vertices_shape
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) :
    f.2.1 = (f.1.1 + 1, f.1.2) ∧
    f.2.2 = (f.1.1, f.1.2 + 1) := by
  have h01 := flux_edge_shape m f hf
  have h02 := realAxisFace_third_vertex_shape m f hf
  constructor
  · exact Prod.ext h01.1.symm h01.2.symm
  · exact Prod.ext h02.1.symm h02.2.symm


private theorem realAxisFace_eq_of_base
    (m : ℕ) {f g : Face}
    (hf : f ∈ facesExact m) (hg : g ∈ facesExact m)
    (hbase : f.1 = g.1) : f = g := by
  have hfs := realAxisFace_vertices_shape m f hf
  have hgs := realAxisFace_vertices_shape m g hg
  apply Prod.ext hbase
  apply Prod.ext
  · calc
      f.2.1 = (f.1.1 + 1, f.1.2) := hfs.1
      _ = (g.1.1 + 1, g.1.2) := by rw [hbase]
      _ = g.2.1 := hgs.1.symm
  · calc
      f.2.2 = (f.1.1, f.1.2 + 1) := hfs.2
      _ = (g.1.1, g.1.2 + 1) := by rw [hbase]
      _ = g.2.2 := hgs.2.symm

/-- Equality of oriented face sides determines both the face and side index. -/
theorem realAxisFaceSideEdge_injective
    (m : ℕ) {f g : Face}
    (hf : f ∈ facesExact m) (hg : g ∈ facesExact m)
    {s t : Fin 3}
    (h : realAxisFaceSideEdge f s = realAxisFaceSideEdge g t) :
    f = g ∧ s = t := by
  have hfs := realAxisFace_vertices_shape m f hf
  have hgs := realAxisFace_vertices_shape m g hg
  have htx :=
    congrArg (fun e : Point × Point => e.1.1) h
  have hty :=
    congrArg (fun e : Point × Point => e.1.2) h
  have hhx :=
    congrArg (fun e : Point × Point => e.2.1) h
  have hhy :=
    congrArg (fun e : Point × Point => e.2.2) h
  have hst : s = t := by
    fin_cases s <;> fin_cases t
    all_goals
      simp [realAxisFaceSideEdge, hfs.1, hfs.2,
        hgs.1, hgs.2] at htx hty hhx hhy ⊢ <;> omega
  subst t
  have htail := congrArg Prod.fst h
  have hbase : f.1 = g.1 := by
    fin_cases s
    · exact htail
    · have hx : f.1.1 + 1 = g.1.1 + 1 := by
        simpa [realAxisFaceSideEdge, hfs.1, hgs.1] using
          congrArg Prod.fst htail
      have hy : f.1.2 = g.1.2 := by
        simpa [realAxisFaceSideEdge, hfs.1, hgs.1] using
          congrArg Prod.snd htail
      exact Prod.ext (by omega) hy
    · have hx : f.1.1 = g.1.1 := by
        simpa [realAxisFaceSideEdge, hfs.2, hgs.2] using
          congrArg Prod.fst htail
      have hy : f.1.2 + 1 = g.1.2 + 1 := by
        simpa [realAxisFaceSideEdge, hfs.2, hgs.2] using
          congrArg Prod.snd htail
      exact Prod.ext hx (by omega)
  exact ⟨realAxisFace_eq_of_base m hf hg hbase, rfl⟩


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


private theorem realAxisFaceSideEdges_nodup
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) :
    (realAxisFaceSideEdges f).Nodup := by
  have hshape := realAxisFace_vertices_shape m f hf
  have h01 :
      realAxisFaceSideEdge f 0 ≠ realAxisFaceSideEdge f 1 := by
    intro h
    have hx := congrArg (fun e : Point × Point => e.1.1) h
    simp [realAxisFaceSideEdge, hshape.1] at hx
  have h02 :
      realAxisFaceSideEdge f 0 ≠ realAxisFaceSideEdge f 2 := by
    intro h
    have hy := congrArg (fun e : Point × Point => e.1.2) h
    simp [realAxisFaceSideEdge, hshape.2] at hy
  have h12 :
      realAxisFaceSideEdge f 1 ≠ realAxisFaceSideEdge f 2 := by
    intro h
    have hx := congrArg (fun e : Point × Point => e.1.1) h
    simp [realAxisFaceSideEdge, hshape.1, hshape.2] at hx
  change List.Nodup
    [realAxisFaceSideEdge f 0,
     realAxisFaceSideEdge f 1,
     realAxisFaceSideEdge f 2]
  simp only [List.nodup_cons]
  constructor
  · simpa using (not_or.mpr ⟨h01, h02⟩)
  · constructor
    · simpa only [List.mem_singleton] using h12
    · simp

private theorem facesExact_nodup (m : ℕ) :
    (facesExact m).Nodup := by
  have hflux :
      List.Pairwise (fun e₁ e₂ : Point × Point => e₁ ≠ e₂)
        (fluxEdges m) :=
    List.nodup_iff_pairwise_ne.mp (fluxEdges_nodup m)
  have hpair :
      List.Pairwise
        (fun f g : Face => fluxEdge f ≠ fluxEdge g)
        (facesExact m) := by
    simpa only [fluxEdges, List.pairwise_map] using hflux
  exact List.nodup_iff_pairwise_ne.mpr <|
    hpair.imp (by
      intro f g hne hEq
      exact hne (congrArg fluxEdge hEq))

private theorem flatMap_faceSides_nodup
    (m : ℕ) (l : List Face) (hl : l.Nodup)
    (hvalid : ∀ f ∈ l, f ∈ facesExact m) :
    (l.flatMap realAxisFaceSideEdges).Nodup := by
  induction l with
  | nil =>
      simp
  | cons f fs ih =>
      have hnd := List.nodup_cons.mp hl
      have hf := hvalid f (by simp)
      have htail : ∀ g ∈ fs, g ∈ facesExact m := by
        intro g hg
        exact hvalid g (by simp [hg])
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨realAxisFaceSideEdges_nodup m f hf,
        ih hnd.2 htail, ?_⟩
      intro e he z hz hEq
      have he' : ∃ s : Fin 3, e = realAxisFaceSideEdge f s := by
        simp [realAxisFaceSideEdges] at he
        rcases he with he | he | he
        · exact ⟨0, he⟩
        · exact ⟨1, he⟩
        · exact ⟨2, he⟩
      rcases List.mem_flatMap.mp hz with ⟨g, hg, hgz⟩
      have hgvalid := htail g hg
      have hfg : f ≠ g := by
        intro h
        subst g
        exact hnd.1 hg
      have hgz' : ∃ t : Fin 3, z = realAxisFaceSideEdge g t := by
        simp [realAxisFaceSideEdges] at hgz
        rcases hgz with h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
      rcases he' with ⟨s, rfl⟩
      rcases hgz' with ⟨t, rfl⟩
      exact hfg (realAxisFaceSideEdge_injective m hf hgvalid hEq).1

/-- Every oriented face-side occurrence in the multiedge inventory is unique. -/
theorem realAxisAllFaceSideEdges_nodup (m : ℕ) :
    (realAxisAllFaceSideEdges m).Nodup := by
  unfold realAxisAllFaceSideEdges
  exact flatMap_faceSides_nodup m (facesExact m)
    (facesExact_nodup m) (by intro f hf; exact hf)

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


private theorem triangle_incident_edges_length
    {α : Type*} [DecidableEq α]
    (a b c p : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ([(a, b), (b, c), (c, a)].filter
      (fun e => decide (e.1 = p ∨ e.2 = p))).length =
    if p = a ∨ p = b ∨ p = c then 2 else 0 := by
  by_cases hpa : p = a
  · subst p
    simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  · by_cases hpb : p = b
    · subst p
      simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
    · by_cases hpc : p = c
      · subst p
        simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
      · have hap : a ≠ p := by
          intro h
          exact hpa h.symm
        have hbp : b ≠ p := by
          intro h
          exact hpb h.symm
        have hcp : c ≠ p := by
          intro h
          exact hpc h.symm
        simp [hpa, hpb, hpc, hap, hbp, hcp]

private theorem realAxisFaceSideEdges_incidence_length
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) (p : Point) :
    ((realAxisFaceSideEdges f).filter
      (fun e => decide (e.1 = p ∨ e.2 = p))).length =
    if p = f.1 ∨ p = f.2.1 ∨ p = f.2.2 then 2 else 0 := by
  have hshape := realAxisFace_vertices_shape m f hf
  have hab : f.1 ≠ f.2.1 := by
    intro h
    have hx : f.1.1 = f.1.1 + 1 := by
      simpa [hshape.1] using congrArg Prod.fst h
    omega
  have hac : f.1 ≠ f.2.2 := by
    intro h
    have hy : f.1.2 = f.1.2 + 1 := by
      simpa [hshape.2] using congrArg Prod.snd h
    omega
  have hbc : f.2.1 ≠ f.2.2 := by
    intro h
    have hx : f.1.1 + 1 = f.1.1 := by
      simpa [hshape.1, hshape.2] using congrArg Prod.fst h
    omega
  simpa [realAxisFaceSideEdges, realAxisFaceSideEdge] using
    (triangle_incident_edges_length
      f.1 f.2.1 f.2.2 p hab hac hbc)

private theorem faceIncidence_filter_flatMap
    (m : ℕ) (p : Point) (l : List Face)
    (hvalid : ∀ f ∈ l, f ∈ facesExact m) :
    ((l.flatMap realAxisFaceSideEdges).filter
      (fun e => decide (e.1 = p ∨ e.2 = p))).length =
    2 * (l.filter
      (fun f => decide
        (p = f.1 ∨ p = f.2.1 ∨ p = f.2.2))).length := by
  induction l with
  | nil =>
      simp
  | cons f fs ih =>
      have hf := hvalid f (by simp)
      have htail : ∀ g ∈ fs, g ∈ facesExact m := by
        intro g hg
        exact hvalid g (by simp [hg])
      rw [List.flatMap_cons, List.filter_append, List.length_append]
      rw [realAxisFaceSideEdges_incidence_length m f hf p]
      rw [ih htail]
      simp only [List.filter_cons]
      by_cases h : p = f.1 ∨ p = f.2.1 ∨ p = f.2.2
      · simp [h]
        omega
      · simp [h]

/-- Number of exact faces incident to a geometric point. -/
def realAxisFaceIncidenceCount (m : ℕ) (p : Point) : ℕ :=
  ((facesExact m).filter
    (fun f => decide
      (p = f.1 ∨ p = f.2.1 ∨ p = f.2.2))).length

/-- The multiedge degree is twice the number of incident faces. -/
theorem realAxisMultiEdgeDegree_eq_two_mul_faceIncidenceCount
    (m : ℕ) (p : Point) :
    realAxisMultiEdgeDegree m p =
      2 * realAxisFaceIncidenceCount m p := by
  simp only [realAxisMultiEdgeDegree, realAxisAllFaceSideEdges,
    realAxisFaceIncidenceCount]
  exact faceIncidence_filter_flatMap m p (facesExact m)
    (by intro f hf; exact hf)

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

namespace EvgenyTheorem

private theorem sum_two_point_indicator
    {α : Type*} [DecidableEq α]
    (s : Finset α) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (∑ x ∈ s, if x = a ∨ x = b then 1 else 0) = 2 := by
  classical
  have hsplit (x : α) :
      (if x = a ∨ x = b then 1 else 0) =
        (if x = a then 1 else 0) +
        (if x = b then 1 else 0) := by
    by_cases hxa : x = a
    · simp [hxa, hab]
    · by_cases hxb : x = b
      · simp [hxb, hab.symm]
      · simp [hxa, hxb]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hsumA :
      (∑ x ∈ s, if x = a then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x hx hxa
      simp [hxa]
    · intro hna
      exact (hna ha).elim
  have hsumB :
      (∑ x ∈ s, if x = b then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x hx hxb
      simp [hxb]
    · intro hnb
      exact (hnb hb).elim
  omega

private theorem realAxisMultiEdgeDegree_as_finset_sum
    (m : ℕ) (p : Point) :
    realAxisMultiEdgeDegree m p =
      ∑ e ∈ (realAxisAllFaceSideEdges m).toFinset,
        if e.1 = p ∨ e.2 = p then 1 else 0 := by
  classical
  unfold realAxisMultiEdgeDegree
  rw [length_filter_eq_sum,
    ← List.sum_toFinset _ (realAxisAllFaceSideEdges_nodup m)]
  simp only [decide_eq_true_eq]

/-- The sum of all occurrence degrees counts both endpoints of
every oriented face-side occurrence. -/
theorem realAxisMultiEdgeDegree_sum (m : ℕ) :
    (∑ p ∈ (vertexOrder m).toFinset,
      realAxisMultiEdgeDegree m p) =
      2 * (realAxisAllFaceSideEdges m).length := by
  classical
  calc
    _ = ∑ p ∈ (vertexOrder m).toFinset,
          ∑ e ∈ (realAxisAllFaceSideEdges m).toFinset,
            if e.1 = p ∨ e.2 = p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact realAxisMultiEdgeDegree_as_finset_sum m p
    _ = ∑ e ∈ (realAxisAllFaceSideEdges m).toFinset,
          ∑ p ∈ (vertexOrder m).toFinset,
            if e.1 = p ∨ e.2 = p then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ e ∈ (realAxisAllFaceSideEdges m).toFinset, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have heList : e ∈ realAxisAllFaceSideEdges m :=
        List.mem_toFinset.mp he
      have hAdj := realAxisAllFaceSideEdges_adjacent m e heList
      have hEnds :=
        EdgeB_mem m e.1.1 e.1.2 e.2.1 e.2.2 hAdj
      have ha : e.1 ∈ (vertexOrder m).toFinset := by
        rw [List.mem_toFinset]
        exact (mem_vertexOrder_iff m e.1).mpr hEnds.1
      have hb : e.2 ∈ (vertexOrder m).toFinset := by
        rw [List.mem_toFinset]
        exact (mem_vertexOrder_iff m e.2).mpr hEnds.2
      have hne : e.1 ≠ e.2 := by
        rcases List.mem_flatMap.mp heList with
          ⟨f, hf, hside⟩
        simp [realAxisFaceSideEdges] at hside
        rcases hside with rfl | rfl | rfl
        · exact realAxisFaceSideEdge_ne m f hf 0
        · exact realAxisFaceSideEdge_ne m f hf 1
        · exact realAxisFaceSideEdge_ne m f hf 2
      simpa only [eq_comm] using
        (sum_two_point_indicator
          (vertexOrder m).toFinset e.1 e.2 ha hb hne)
    _ = 2 * (realAxisAllFaceSideEdges m).toFinset.card := by
      simp
      omega
    _ = 2 * (realAxisAllFaceSideEdges m).length := by
      rw [List.toFinset_card_of_nodup
        (realAxisAllFaceSideEdges_nodup m)]


theorem realAxisMultiEdgeDegree_sum_closed_form (m : ℕ) :
    (∑ p ∈ (vertexOrder m).toFinset,
      realAxisMultiEdgeDegree m p) = 6 * 3^m := by
  rw [realAxisMultiEdgeDegree_sum, realAxisAllFaceSideEdges_length,
    pow_succ]
  ring



theorem realAxisMultiEdgeOperator_trace_closed_form
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide) =
      (12 * 3^m : ℂ) := by
  rw [realAxisMultiEdgeOperator_trace]
  simp only [HilbertIndex, Fintype.sum_prod_type]
  have hpoint (v : Vertex m) (s : C2) :
      realAxisHilbertPoint (v, s) = vpt v := rfl
  simp_rw [hpoint]
  simp only [Fin.sum_univ_two]
  rw [Finset.sum_add_distrib]
  have hsumVNat :
      (∑ v : Vertex m,
        realAxisMultiEdgeDegree m (vpt v)) = 6 * 3^m := by
    calc
      _ = ∑ p ∈ (vertexOrder m).toFinset,
            realAxisMultiEdgeDegree m p :=
        sum_vertex_eq_sum_points (m := m)
          (f := fun p : Point => realAxisMultiEdgeDegree m p)
      _ = 6 * 3^m :=
        realAxisMultiEdgeDegree_sum_closed_form m
  have hsumVC :
      (∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v))) =
        (6 * 3^m : ℂ) := by
    exact_mod_cast hsumVNat
  rw [hsumVC]
  ring


private theorem realAxisFace_eq_corner_O
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m)
    (h : f.1 = (0, 0) ∨
      f.2.1 = (0, 0) ∨ f.2.2 = (0, 0)) :
    f = (((0, 0), (1, 0), (0, 1)) : Face) := by
  have hs := realAxisFace_vertices_shape m f hf
  rcases h with h | h | h
  · have hsecond : f.2.1 = (1, 0) := by
      rw [hs.1, h]
    have hthird : f.2.2 = (0, 1) := by
      rw [hs.2, h]
    exact Prod.ext h (Prod.ext hsecond hthird)
  · have hx : f.1.1 + 1 = 0 := by
      simpa [hs.1] using congrArg Prod.fst h
    omega
  · have hy : f.1.2 + 1 = 0 := by
      simpa [hs.2] using congrArg Prod.snd h
    omega

private theorem realAxisFace_eq_corner_X
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m)
    (h : f.1 = (2 ^ m, 0) ∨
      f.2.1 = (2 ^ m, 0) ∨
      f.2.2 = (2 ^ m, 0)) :
    f =
      (((2 ^ m - 1, 0), (2 ^ m, 0),
        (2 ^ m - 1, 1)) : Face) := by
  have hs := realAxisFace_vertices_shape m f hf
  have hb := face_bounds m f hf
  rcases h with h | h | h
  · have hx : f.2.1.1 ≤ 2 ^ m := hb.2.1.1
    rw [hs.1] at hx
    have heq := congrArg Prod.fst h
    omega
  · have hx : f.1.1 + 1 = 2 ^ m := by
      simpa [hs.1] using congrArg Prod.fst h
    have hy : f.1.2 = 0 := by
      simpa [hs.1] using congrArg Prod.snd h
    have hbase : f.1 = (2 ^ m - 1, 0) := by
      apply Prod.ext
      · omega
      · exact hy
    have hthird : f.2.2 = (2 ^ m - 1, 1) := by
      rw [hs.2, hbase]
    exact Prod.ext hbase (Prod.ext h hthird)
  · have hy : f.1.2 + 1 = 0 := by
      simpa [hs.2] using congrArg Prod.snd h
    omega

private theorem realAxisFace_eq_corner_Y
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m)
    (h : f.1 = (0, 2 ^ m) ∨
      f.2.1 = (0, 2 ^ m) ∨
      f.2.2 = (0, 2 ^ m)) :
    f =
      (((0, 2 ^ m - 1), (1, 2 ^ m - 1),
        (0, 2 ^ m)) : Face) := by
  have hs := realAxisFace_vertices_shape m f hf
  have hb := face_bounds m f hf
  rcases h with h | h | h
  · have hy : f.2.2.2 ≤ 2 ^ m := hb.2.2.2
    rw [hs.2] at hy
    have heq := congrArg Prod.snd h
    omega
  · have hx : f.1.1 + 1 = 0 := by
      simpa [hs.1] using congrArg Prod.fst h
    omega
  · have hx : f.1.1 = 0 := by
      simpa [hs.2] using congrArg Prod.fst h
    have hy : f.1.2 + 1 = 2 ^ m := by
      simpa [hs.2] using congrArg Prod.snd h
    have hbase : f.1 = (0, 2 ^ m - 1) := by
      apply Prod.ext
      · exact hx
      · omega
    have hsecond : f.2.1 = (1, 2 ^ m - 1) := by
      rw [hs.1, hbase]
    exact Prod.ext hbase (Prod.ext hsecond h)


private theorem facesExact_nodup_local (m : ℕ) :
    (facesExact m).Nodup := by
  have hflux :
      List.Pairwise (fun e₁ e₂ : Point × Point => e₁ ≠ e₂)
        (fluxEdges m) :=
    List.nodup_iff_pairwise_ne.mp (fluxEdges_nodup m)
  have hpair :
      List.Pairwise
        (fun f g : Face => fluxEdge f ≠ fluxEdge g)
        (facesExact m) := by
    simpa only [fluxEdges, List.pairwise_map] using hflux
  exact List.nodup_iff_pairwise_ne.mpr <|
    hpair.imp (by
      intro f g hne hEq
      exact hne (congrArg fluxEdge hEq))

private theorem realAxisFaceIncidenceCount_eq_one_of_unique
    (m : ℕ) (p : Point) (f₀ : Face)
    (hf₀ : f₀ ∈ facesExact m)
    (hp₀ : p = f₀.1 ∨ p = f₀.2.1 ∨ p = f₀.2.2)
    (hunique : ∀ f, f ∈ facesExact m →
      (p = f.1 ∨ p = f.2.1 ∨ p = f.2.2) → f = f₀) :
    realAxisFaceIncidenceCount m p = 1 := by
  classical
  unfold realAxisFaceIncidenceCount
  rw [length_filter_eq_sum]
  rw [← List.sum_toFinset _ (facesExact_nodup_local m)]
  simp only [decide_eq_true_eq]
  rw [Finset.sum_eq_single f₀]
  · simp [hp₀]
  · intro f hf hne
    have hfalse : ¬ (p = f.1 ∨ p = f.2.1 ∨ p = f.2.2) := by
      intro h
      exact hne (hunique f (List.mem_toFinset.mp hf) h)
    simp [hfalse]
  · intro hnot
    exact (hnot (List.mem_toFinset.mpr hf₀)).elim

theorem realAxisFaceIncidenceCount_corner_O (m : ℕ) :
    realAxisFaceIncidenceCount m (0, 0) = 1 := by
  let f₀ : Face := (((0, 0), (1, 0), (0, 1)))
  have hf₀ : f₀ ∈ facesExact m := by
    obtain ⟨f, hf, hEq⟩ := face_corner_O m
    simpa [f₀] using hEq ▸ hf
  apply realAxisFaceIncidenceCount_eq_one_of_unique m (0, 0) f₀ hf₀
  · simp [f₀]
  · intro f hf hp
    apply realAxisFace_eq_corner_O m f hf
    simpa only [eq_comm] using hp

theorem realAxisFaceIncidenceCount_corner_X (m : ℕ) :
    realAxisFaceIncidenceCount m (2 ^ m, 0) = 1 := by
  let f₀ : Face :=
    (((2 ^ m - 1, 0), (2 ^ m, 0), (2 ^ m - 1, 1)))
  have hf₀ : f₀ ∈ facesExact m := by
    obtain ⟨f, hf, hEq⟩ := face_corner_X m
    simpa [f₀] using hEq ▸ hf
  apply realAxisFaceIncidenceCount_eq_one_of_unique m (2 ^ m, 0) f₀ hf₀
  · simp [f₀]
  · intro f hf hp
    apply realAxisFace_eq_corner_X m f hf
    simpa only [eq_comm] using hp

theorem realAxisFaceIncidenceCount_corner_Y (m : ℕ) :
    realAxisFaceIncidenceCount m (0, 2 ^ m) = 1 := by
  let f₀ : Face :=
    (((0, 2 ^ m - 1), (1, 2 ^ m - 1), (0, 2 ^ m)))
  have hf₀ : f₀ ∈ facesExact m := by
    obtain ⟨f, hf, hEq⟩ := face_corner_Y m
    simpa [f₀] using hEq ▸ hf
  apply realAxisFaceIncidenceCount_eq_one_of_unique m (0, 2 ^ m) f₀ hf₀
  · simp [f₀]
  · intro f hf hp
    apply realAxisFace_eq_corner_Y m f hf
    simpa only [eq_comm] using hp


theorem realAxisMultiEdgeDegree_corner_O (m : ℕ) :
    realAxisMultiEdgeDegree m (0, 0) = 2 := by
  rw [realAxisMultiEdgeDegree_eq_two_mul_faceIncidenceCount,
    realAxisFaceIncidenceCount_corner_O]

theorem realAxisMultiEdgeDegree_corner_X (m : ℕ) :
    realAxisMultiEdgeDegree m (2 ^ m, 0) = 2 := by
  rw [realAxisMultiEdgeDegree_eq_two_mul_faceIncidenceCount,
    realAxisFaceIncidenceCount_corner_X]

theorem realAxisMultiEdgeDegree_corner_Y (m : ℕ) :
    realAxisMultiEdgeDegree m (0, 2 ^ m) = 2 := by
  rw [realAxisMultiEdgeDegree_eq_two_mul_faceIncidenceCount,
    realAxisFaceIncidenceCount_corner_Y]


theorem pdeg_sum_closed_form (m : ℕ) :
    ∑ p ∈ (vertexOrder m).toFinset, pdeg m p = 6 * 3 ^ m := by
  induction m with
  | zero =>
      decide
  | succ m ih =>
      have hA :
          ∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if q ∈ (vertexOrder m).toFinset then pdeg m q else 0) =
            ∑ q ∈ (vertexOrder m).toFinset, pdeg m q := by
        rw [sum_succ_A]
        · apply Finset.sum_congr rfl
          intro q hq
          simp [hq]
        · intro q hq hnot
          simp [hnot]

      have hB :
          ∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if 2 ^ m ≤ q.1 ∧
                  (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1 - 2 ^ m, q.2) else 0) =
            ∑ q ∈ (vertexOrder m).toFinset, pdeg m q := by
        rw [sum_succ_B]
        · apply Finset.sum_congr rfl
          intro q hq
          simp only [shiftPoint]
          have hle : 2 ^ m ≤ q.1 + 2 ^ m := by omega
          have hsub : q.1 + 2 ^ m - 2 ^ m = q.1 := by omega
          simp [hle, hsub, hq]
        · intro q hq hnot
          by_cases hq' : 2 ^ m ≤ q.1 ∧
              (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
          · exfalso
            apply hnot
            rw [Finset.mem_image]
            refine ⟨(q.1 - 2 ^ m, q.2), hq'.2, ?_⟩
            simp only [shiftPoint]
            ext <;> simp <;> omega
          · simp only [if_neg hq']

      have hC :
          ∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if 2 ^ m ≤ q.2 ∧
                  (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1, q.2 - 2 ^ m) else 0) =
            ∑ q ∈ (vertexOrder m).toFinset, pdeg m q := by
        rw [sum_succ_C]
        · apply Finset.sum_congr rfl
          intro q hq
          simp only [shiftPoint]
          have hle : 2 ^ m ≤ q.2 + 2 ^ m := by omega
          have hsub : q.2 + 2 ^ m - 2 ^ m = q.2 := by omega
          simp [hle, hsub, hq]
        · intro q hq hnot
          by_cases hq' : 2 ^ m ≤ q.2 ∧
              (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
          · exfalso
            apply hnot
            rw [Finset.mem_image]
            refine ⟨(q.1, q.2 - 2 ^ m), hq'.2, ?_⟩
            simp only [shiftPoint]
            ext <;> simp <;> omega
          · simp only [if_neg hq']

      calc
        ∑ q ∈ (vertexOrder (m + 1)).toFinset, pdeg (m + 1) q =
            ∑ q ∈ (vertexOrder (m + 1)).toFinset, (
              (if q ∈ (vertexOrder m).toFinset then pdeg m q else 0) +
              (if 2 ^ m ≤ q.1 ∧
                  (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1 - 2 ^ m, q.2) else 0) +
              (if 2 ^ m ≤ q.2 ∧
                  (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1, q.2 - 2 ^ m) else 0)) := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  exact pdeg_succ m q
        _ =
            (∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if q ∈ (vertexOrder m).toFinset then pdeg m q else 0)) +
            (∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if 2 ^ m ≤ q.1 ∧
                  (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1 - 2 ^ m, q.2) else 0)) +
            (∑ q ∈ (vertexOrder (m + 1)).toFinset,
              (if 2 ^ m ≤ q.2 ∧
                  (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
                then pdeg m (q.1, q.2 - 2 ^ m) else 0)) := by
                  simp only [Finset.sum_add_distrib]
        _ =
            (∑ q ∈ (vertexOrder m).toFinset, pdeg m q) +
            (∑ q ∈ (vertexOrder m).toFinset, pdeg m q) +
            (∑ q ∈ (vertexOrder m).toFinset, pdeg m q) := by
                  rw [hA, hB, hC]
        _ = 6 * 3 ^ (m + 1) := by
                  rw [ih, pow_succ]
                  ring


private theorem realAxisFaceSideEdge_ne_reverse
    (m : ℕ) (f g : Face)
    (hf : f ∈ facesExact m) (hg : g ∈ facesExact m)
    (s t : Fin 3) :
    realAxisFaceSideEdge f s ≠
      ((realAxisFaceSideEdge g t).2, (realAxisFaceSideEdge g t).1) := by
  intro h
  have hfs := realAxisFace_vertices_shape m f hf
  have hgs := realAxisFace_vertices_shape m g hg
  have htx := congrArg (fun e : Point × Point => e.1.1) h
  have hty := congrArg (fun e : Point × Point => e.1.2) h
  have hhx := congrArg (fun e : Point × Point => e.2.1) h
  have hhy := congrArg (fun e : Point × Point => e.2.2) h
  fin_cases s <;> fin_cases t
  all_goals
    simp [realAxisFaceSideEdge, hfs.1, hfs.2,
      hgs.1, hgs.2] at htx hty hhx hhy <;> omega

private theorem realAxisAllFaceSideEdges_no_reverse
    (m : ℕ) (e z : Point × Point)
    (he : e ∈ realAxisAllFaceSideEdges m)
    (hz : z ∈ realAxisAllFaceSideEdges m) :
    e ≠ (z.2, z.1) := by
  rcases List.mem_flatMap.mp he with ⟨f, hf, hsideE⟩
  rcases List.mem_flatMap.mp hz with ⟨g, hg, hsideZ⟩
  have heSides : ∃ s : Fin 3, e = realAxisFaceSideEdge f s := by
    simp [realAxisFaceSideEdges] at hsideE
    rcases hsideE with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have hzSides : ∃ t : Fin 3, z = realAxisFaceSideEdge g t := by
    simp [realAxisFaceSideEdges] at hsideZ
    rcases hsideZ with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  rcases heSides with ⟨s, rfl⟩
  rcases hzSides with ⟨t, rfl⟩
  exact realAxisFaceSideEdge_ne_reverse m f g hf hg s t

private theorem realAxisAllFaceSideEdges_ne
    (m : ℕ) (e : Point × Point)
    (he : e ∈ realAxisAllFaceSideEdges m) :
    e.1 ≠ e.2 := by
  rcases List.mem_flatMap.mp he with ⟨f, hf, hside⟩
  simp [realAxisFaceSideEdges] at hside
  rcases hside with rfl | rfl | rfl
  · exact realAxisFaceSideEdge_ne m f hf 0
  · exact realAxisFaceSideEdge_ne m f hf 1
  · exact realAxisFaceSideEdge_ne m f hf 2

private def realAxisIncidentOtherEndpoint
    (p : Point) (e : Point × Point) : Point :=
  if e.1 = p then e.2 else e.1

private theorem realAxisIncidentOtherEndpoint_injective
    (m : ℕ) (p : Point) (e z : Point × Point)
    (he : e ∈ realAxisAllFaceSideEdges m)
    (hz : z ∈ realAxisAllFaceSideEdges m)
    (heIncident : e.1 = p ∨ e.2 = p)
    (hzIncident : z.1 = p ∨ z.2 = p)
    (hEq :
      realAxisIncidentOtherEndpoint p e =
        realAxisIncidentOtherEndpoint p z) :
    e = z := by
  have heNe := realAxisAllFaceSideEdges_ne m e he
  have hzNe := realAxisAllFaceSideEdges_ne m z hz
  unfold realAxisIncidentOtherEndpoint at hEq
  rcases heIncident with heTail | heHead
  · rcases hzIncident with hzTail | hzHead
    · simp [heTail, hzTail] at hEq
      exact Prod.ext (heTail.trans hzTail.symm) hEq
    · have hzLeft : z.1 ≠ p := by
        intro h
        exact hzNe (h.trans hzHead.symm)
      simp [heTail, hzLeft] at hEq
      have hrev : e = (z.2, z.1) := by
        apply Prod.ext
        · exact heTail.trans hzHead.symm
        · exact hEq
      exact ((realAxisAllFaceSideEdges_no_reverse m e z he hz) hrev).elim
  · have heLeft : e.1 ≠ p := by
      intro h
      exact heNe (h.trans heHead.symm)
    rcases hzIncident with hzTail | hzHead
    · simp [heLeft, hzTail] at hEq
      have hrev : e = (z.2, z.1) := by
        apply Prod.ext
        · exact hEq
        · exact heHead.trans hzTail.symm
      exact ((realAxisAllFaceSideEdges_no_reverse m e z he hz) hrev).elim
    · have hzLeft : z.1 ≠ p := by
        intro h
        exact hzNe (h.trans hzHead.symm)
      simp [heLeft, hzLeft] at hEq
      exact Prod.ext hEq (heHead.trans hzHead.symm)

private theorem realAxisList_map_nodup_of_injOn
    {α β : Type*} (f : α → β) :
    ∀ (l : List α), l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      (l.map f).Nodup
  | [], _, _ => by
      simp
  | a :: l, hnd, hinj => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hmem
        have hab : a = b :=
          hinj a (by simp) b (by simp [hb]) hEq.symm
        exact hnd'.1 (by simpa [hab] using hb)
      · apply realAxisList_map_nodup_of_injOn f l hnd'.2
        intro x hx y hy hxy
        exact hinj x (by simp [hx]) y (by simp [hy]) hxy

theorem realAxisMultiEdgeDegree_le_pdeg
    (m : ℕ) (p : Point) :
    realAxisMultiEdgeDegree m p ≤ pdeg m p := by
  classical
  let L : List (Point × Point) :=
    (realAxisAllFaceSideEdges m).filter
      (fun e => decide (e.1 = p ∨ e.2 = p))
  let N : List Point :=
    (vertexOrder m).filter
      (fun q => EdgeB m p.1 p.2 q.1 q.2)

  have hLnodup : L.Nodup :=
    (realAxisAllFaceSideEdges_nodup m).filter _

  have hMapNodup :
      (L.map (realAxisIncidentOtherEndpoint p)).Nodup := by
    apply realAxisList_map_nodup_of_injOn
      (realAxisIncidentOtherEndpoint p) L hLnodup
    intro e he z hz hEq
    have he' := List.mem_filter.mp he
    have hz' := List.mem_filter.mp hz
    have heIncident : e.1 = p ∨ e.2 = p := by
      simpa only [decide_eq_true_eq] using he'.2
    have hzIncident : z.1 = p ∨ z.2 = p := by
      simpa only [decide_eq_true_eq] using hz'.2
    exact realAxisIncidentOtherEndpoint_injective
      m p e z he'.1 hz'.1 heIncident hzIncident hEq

  have hsubset :
      (L.map (realAxisIncidentOtherEndpoint p)).toFinset ⊆
        N.toFinset := by
    intro q hq
    have hqList :
        q ∈ L.map (realAxisIncidentOtherEndpoint p) :=
      List.mem_toFinset.mp hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hqList
    have he' := List.mem_filter.mp he
    have hIncident : e.1 = p ∨ e.2 = p := by
      simpa only [decide_eq_true_eq] using he'.2
    have hAdj := realAxisAllFaceSideEdges_adjacent m e he'.1
    by_cases htail : e.1 = p
    · have hEdge :
          EdgeB m p.1 p.2 e.2.1 e.2.2 = true := by
        simpa [htail] using hAdj
      have hvertex : e.2 ∈ vertexOrder m :=
        (mem_vertexOrder_iff m e.2).mpr
          (EdgeB_mem m p.1 p.2 e.2.1 e.2.2 hEdge).2
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      have hOtherVertex :
          realAxisIncidentOtherEndpoint p e ∈ vertexOrder m := by
        simpa [realAxisIncidentOtherEndpoint, htail] using hvertex
      exact ⟨hOtherVertex, by
        simpa [realAxisIncidentOtherEndpoint, htail] using hEdge⟩
    · have hhead : e.2 = p := by
        rcases hIncident with h | h
        · exact (htail h).elim
        · exact h
      have hEdge :
          EdgeB m p.1 p.2 e.1.1 e.1.2 = true := by
        rw [EdgeB_symm m]
        simpa [hhead] using hAdj
      have hvertex : e.1 ∈ vertexOrder m :=
        (mem_vertexOrder_iff m e.1).mpr
          (EdgeB_mem m p.1 p.2 e.1.1 e.1.2 hEdge).2
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      have hOtherVertex :
          realAxisIncidentOtherEndpoint p e ∈ vertexOrder m := by
        simpa [realAxisIncidentOtherEndpoint, htail] using hvertex
      exact ⟨hOtherVertex, by
        simpa [realAxisIncidentOtherEndpoint, htail] using hEdge⟩

  have hNnodup : N.Nodup :=
    (vertexOrder_nodup m).filter _

  change L.length ≤ N.length
  calc
    L.length =
        (L.map (realAxisIncidentOtherEndpoint p)).length := by
          simp
    _ = (L.map (realAxisIncidentOtherEndpoint p)).toFinset.card := by
          exact (List.toFinset_card_of_nodup hMapNodup).symm
    _ ≤ N.toFinset.card :=
          Finset.card_le_card hsubset
    _ = N.length :=
          List.toFinset_card_of_nodup hNnodup

theorem realAxisMultiEdgeDegree_eq_pdeg
    (m : ℕ) (p : Point) (hp : p ∈ vertexOrder m) :
    realAxisMultiEdgeDegree m p = pdeg m p := by
  by_contra hne
  have hlt :
      realAxisMultiEdgeDegree m p < pdeg m p := by
    have hle := realAxisMultiEdgeDegree_le_pdeg m p
    omega
  have hstrict :
      (∑ q ∈ (vertexOrder m).toFinset,
        realAxisMultiEdgeDegree m q) <
      (∑ q ∈ (vertexOrder m).toFinset, pdeg m q) := by
    apply Finset.sum_lt_sum
    · intro q hq
      exact realAxisMultiEdgeDegree_le_pdeg m q
    · exact ⟨p, List.mem_toFinset.mpr hp, hlt⟩
  rw [realAxisMultiEdgeDegree_sum_closed_form, pdeg_sum_closed_form] at hstrict
  omega


/-- Every graph edge between vertices occurs as a side of an exact face.
Together with `realAxisAllFaceSideEdges_undirected_unique`, this identifies
the face-side inventory with the undirected edge set of `SG(m)`. -/
theorem realAxisAllFaceSideEdges_covers_graph_edge
    (m : ℕ) (p q : Point)
    (hp : p ∈ vertexOrder m)
    (hq : q ∈ vertexOrder m)
    (hEdge : EdgeB m p.1 p.2 q.1 q.2 = true) :
    ∃ e ∈ realAxisAllFaceSideEdges m,
      (e.1 = p ∧ e.2 = q) ∨ (e.1 = q ∧ e.2 = p) := by
  classical
  let L : List (Point × Point) :=
    (realAxisAllFaceSideEdges m).filter
      (fun e => decide (e.1 = p ∨ e.2 = p))
  let N : List Point :=
    (vertexOrder m).filter
      (fun r => EdgeB m p.1 p.2 r.1 r.2)

  have hLnodup : L.Nodup :=
    (realAxisAllFaceSideEdges_nodup m).filter _

  have hMapNodup :
      (L.map (realAxisIncidentOtherEndpoint p)).Nodup := by
    apply realAxisList_map_nodup_of_injOn
      (realAxisIncidentOtherEndpoint p) L hLnodup
    intro e he z hz hEq
    have he' := List.mem_filter.mp he
    have hz' := List.mem_filter.mp hz
    have heIncident : e.1 = p ∨ e.2 = p := by
      simpa only [decide_eq_true_eq] using he'.2
    have hzIncident : z.1 = p ∨ z.2 = p := by
      simpa only [decide_eq_true_eq] using hz'.2
    exact realAxisIncidentOtherEndpoint_injective
      m p e z he'.1 hz'.1 heIncident hzIncident hEq

  have hsubset :
      (L.map (realAxisIncidentOtherEndpoint p)).toFinset ⊆
        N.toFinset := by
    intro r hr
    have hrList :
        r ∈ L.map (realAxisIncidentOtherEndpoint p) :=
      List.mem_toFinset.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrList
    have he' := List.mem_filter.mp he
    have hIncident : e.1 = p ∨ e.2 = p := by
      simpa only [decide_eq_true_eq] using he'.2
    have hAdj := realAxisAllFaceSideEdges_adjacent m e he'.1
    by_cases htail : e.1 = p
    · have hEdge' :
          EdgeB m p.1 p.2 e.2.1 e.2.2 = true := by
        simpa [htail] using hAdj
      have hvertex : e.2 ∈ vertexOrder m :=
        (mem_vertexOrder_iff m e.2).mpr
          (EdgeB_mem m p.1 p.2 e.2.1 e.2.2 hEdge').2
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      have hOtherVertex :
          realAxisIncidentOtherEndpoint p e ∈ vertexOrder m := by
        simpa [realAxisIncidentOtherEndpoint, htail] using hvertex
      exact ⟨hOtherVertex, by
        simpa [realAxisIncidentOtherEndpoint, htail] using hEdge'⟩
    · have hhead : e.2 = p := by
        rcases hIncident with h | h
        · exact (htail h).elim
        · exact h
      have hEdge' :
          EdgeB m p.1 p.2 e.1.1 e.1.2 = true := by
        rw [EdgeB_symm m]
        simpa [hhead] using hAdj
      have hvertex : e.1 ∈ vertexOrder m :=
        (mem_vertexOrder_iff m e.1).mpr
          (EdgeB_mem m p.1 p.2 e.1.1 e.1.2 hEdge').2
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      have hOtherVertex :
          realAxisIncidentOtherEndpoint p e ∈ vertexOrder m := by
        simpa [realAxisIncidentOtherEndpoint, htail] using hvertex
      exact ⟨hOtherVertex, by
        simpa [realAxisIncidentOtherEndpoint, htail] using hEdge'⟩

  have hNnodup : N.Nodup :=
    (vertexOrder_nodup m).filter _

  have hlength :
      (L.map (realAxisIncidentOtherEndpoint p)).length = N.length := by
    simpa [L, N, realAxisMultiEdgeDegree, pdeg] using
      (realAxisMultiEdgeDegree_eq_pdeg m p hp)

  have hcard :
      (L.map (realAxisIncidentOtherEndpoint p)).toFinset.card =
        N.toFinset.card := by
    rw [List.toFinset_card_of_nodup hMapNodup,
      List.toFinset_card_of_nodup hNnodup]
    exact hlength

  have hsets :
      (L.map (realAxisIncidentOtherEndpoint p)).toFinset =
        N.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsubset
    rw [hcard]

  have hqN : q ∈ N := by
    change q ∈ (vertexOrder m).filter
      (fun r => EdgeB m p.1 p.2 r.1 r.2)
    exact List.mem_filter.mpr ⟨hq, hEdge⟩

  have hqMapped :
      q ∈ (L.map (realAxisIncidentOtherEndpoint p)).toFinset := by
    rw [hsets]
    exact List.mem_toFinset.mpr hqN

  have hqMap :
      q ∈ L.map (realAxisIncidentOtherEndpoint p) :=
    List.mem_toFinset.mp hqMapped

  obtain ⟨e, he, hOther⟩ := List.mem_map.mp hqMap
  have he' := List.mem_filter.mp he
  have hIncident : e.1 = p ∨ e.2 = p := by
    simpa only [decide_eq_true_eq] using he'.2

  by_cases htail : e.1 = p
  · have hsecond : e.2 = q := by
      simpa [realAxisIncidentOtherEndpoint, htail] using hOther
    exact ⟨e, he'.1, Or.inl ⟨htail, hsecond⟩⟩
  · have hhead : e.2 = p := hIncident.resolve_left htail
    have hfirst : e.1 = q := by
      simpa [realAxisIncidentOtherEndpoint, htail] using hOther
    exact ⟨e, he'.1, Or.inr ⟨hfirst, hhead⟩⟩

/-- No two face-side occurrences represent the same undirected edge. -/
theorem realAxisAllFaceSideEdges_undirected_unique
    (m : ℕ) (e z : Point × Point)
    (he : e ∈ realAxisAllFaceSideEdges m)
    (hz : z ∈ realAxisAllFaceSideEdges m)
    (hSame :
      (e.1 = z.1 ∧ e.2 = z.2) ∨
      (e.1 = z.2 ∧ e.2 = z.1)) :
    e = z := by
  rcases hSame with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · have hrev : e = (z.2, z.1) := Prod.ext h₁ h₂
    exact ((realAxisAllFaceSideEdges_no_reverse m e z he hz) hrev).elim


/-- The graph degree is twice the number of exact faces incident to a vertex. -/
theorem pdeg_eq_two_mul_faceIncidenceCount
    (m : ℕ) (p : Point) (hp : p ∈ vertexOrder m) :
    pdeg m p = 2 * realAxisFaceIncidenceCount m p := by
  rw [← realAxisMultiEdgeDegree_eq_pdeg m p hp]
  exact realAxisMultiEdgeDegree_eq_two_mul_faceIncidenceCount m p

/-- Every vertex of the exact graph has even degree. -/
theorem pdeg_even
    (m : ℕ) (p : Point) (hp : p ∈ vertexOrder m) :
    Even (pdeg m p) := by
  refine ⟨realAxisFaceIncidenceCount m p, ?_⟩
  rw [pdeg_eq_two_mul_faceIncidenceCount m p hp]
  omega

/-- The total number of vertex-face incidences is three times the number
of exact faces. -/
theorem realAxisFaceIncidenceCount_sum_closed_form (m : ℕ) :
    (∑ p ∈ (vertexOrder m).toFinset,
      realAxisFaceIncidenceCount m p) = 3 * 3 ^ m := by
  have htotal :
      6 * 3 ^ m =
        2 * (∑ p ∈ (vertexOrder m).toFinset,
          realAxisFaceIncidenceCount m p) := by
    calc
      6 * 3 ^ m =
          ∑ p ∈ (vertexOrder m).toFinset, pdeg m p :=
        (pdeg_sum_closed_form m).symm
      _ = ∑ p ∈ (vertexOrder m).toFinset,
            2 * realAxisFaceIncidenceCount m p := by
          apply Finset.sum_congr rfl
          intro p hp
          exact pdeg_eq_two_mul_faceIncidenceCount m p
            (List.mem_toFinset.mp hp)
      _ = 2 * (∑ p ∈ (vertexOrder m).toFinset,
            realAxisFaceIncidenceCount m p) := by
          rw [← Finset.mul_sum]
  omega


/-- Each oriented face-side block is Hermitian. -/
theorem realAxisFaceSideBlock_hermitian
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    Matrix.conjTranspose
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side) =
    realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side := by
  classical
  ext u v
  simp only [Matrix.conjTranspose_apply]
  let p := realAxisHilbertPoint u
  let q := realAxisHilbertPoint v
  let e := realAxisFaceSideEdge f side
  let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
  have hedge : e.1 ≠ e.2 := by
    simpa [e] using realAxisFaceSideEdge_ne m f hf side
  have hstarAdj (i j : C2) :
      star ((Matrix.conjTranspose U) j i) = U i j := by
    simp only [Matrix.conjTranspose_apply, star_star]
  have hstar (i j : C2) :
      star (U j i) = (Matrix.conjTranspose U) i j := by
    simp only [Matrix.conjTranspose_apply]
  change
    star (if q = p then 0 else
      if q = e.1 ∧ p = e.2 then -(U v.2 u.2)
      else if q = e.2 ∧ p = e.1 then
        -((Matrix.conjTranspose U) v.2 u.2)
      else 0) =
    if p = q then 0 else
      if p = e.1 ∧ q = e.2 then -(U u.2 v.2)
      else if p = e.2 ∧ q = e.1 then
        -((Matrix.conjTranspose U) u.2 v.2)
      else 0
  by_cases hdiag : p = q
  · simp only [if_pos hdiag, if_pos hdiag.symm]
    simp
  · have hdiag' : q ≠ p := Ne.symm hdiag
    by_cases hfwd : p = e.1 ∧ q = e.2
    · have hleftFalse : ¬ (q = e.1 ∧ p = e.2) := by
        rintro ⟨hq, hp⟩
        exact hedge (hfwd.1.symm.trans hp)
      have hleftTrue : q = e.2 ∧ p = e.1 :=
        ⟨hfwd.2, hfwd.1⟩
      simp only [if_neg hdiag', if_neg hleftFalse,
        if_pos hleftTrue, if_neg hdiag, if_pos hfwd]
      calc
        star (-((Matrix.conjTranspose U) v.2 u.2)) =
            -star ((Matrix.conjTranspose U) v.2 u.2) := by simp
        _ = -U u.2 v.2 :=
          congrArg (fun z : ℂ => -z) (hstarAdj u.2 v.2)
    · by_cases hbwd : p = e.2 ∧ q = e.1
      · have hrightFalse : ¬ (p = e.1 ∧ q = e.2) := by
          rintro ⟨hp, hq⟩
          exact hedge (hp.symm.trans hbwd.1)
        have hleftFalse : ¬ (q = e.2 ∧ p = e.1) := by
          rintro ⟨hq, hp⟩
          exact hedge (hp.symm.trans hbwd.1)
        have hleftTrue : q = e.1 ∧ p = e.2 :=
          ⟨hbwd.2, hbwd.1⟩
        simp only [if_neg hdiag', if_pos hleftTrue,
          if_neg hleftFalse, if_neg hdiag, if_neg hrightFalse,
          if_pos hbwd]
        calc
          star (-(U v.2 u.2)) =
              -star (U v.2 u.2) := by simp
          _ = -((Matrix.conjTranspose U) u.2 v.2) :=
            congrArg (fun z : ℂ => -z) (hstar u.2 v.2)
      · have hleftFalse :
            ¬ (q = e.1 ∧ p = e.2) := by
          intro h
          exact hbwd ⟨h.2, h.1⟩
        have hleftFalse' :
            ¬ (q = e.2 ∧ p = e.1) := by
          intro h
          exact hfwd ⟨h.2, h.1⟩
        simp only [if_neg hdiag', if_neg hleftFalse,
          if_neg hleftFalse', if_neg hdiag, if_neg hfwd,
          if_neg hbwd]
        simp
private theorem matrix_list_sum_hermitian
    {ι : Type*} (xs : List (Matrix ι ι ℂ))
    (hxs : ∀ M ∈ xs, Matrix.conjTranspose M = M) :
    Matrix.conjTranspose xs.sum = xs.sum := by
  induction xs with
  | nil =>
      simp
  | cons M xs ih =>
      have hM := hxs M (by simp)
      have htail : ∀ X ∈ xs, Matrix.conjTranspose X = X := by
        intro X hX
        exact hxs X (by simp [hX])
      simp only [List.sum_cons, Matrix.conjTranspose_add,
        hM, ih htail]

/-- The sum of all oriented face-side transports is Hermitian. -/
theorem realAxisMultiEdgeAdjacency_hermitian
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.conjTranspose
      (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) =
    realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide := by
  classical
  unfold realAxisMultiEdgeAdjacency
  apply matrix_list_sum_hermitian
  intro M hM
  unfold realAxisMultiEdgeSideBlocks at hM
  rcases List.mem_flatMap.mp hM with ⟨f, hf, hside⟩
  have hside' :
      M = realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 0 ∨
      M = realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 1 ∨
      M = realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 2 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hside
  rcases hside' with h | h | h
  · rw [h]
    exact realAxisFaceSideBlock_hermitian m
      angleOfSide axisOfFaceSide f hf 0
  · rw [h]
    exact realAxisFaceSideBlock_hermitian m
      angleOfSide axisOfFaceSide f hf 1
  · rw [h]
    exact realAxisFaceSideBlock_hermitian m
      angleOfSide axisOfFaceSide f hf 2

/-- The occurrence-degree diagonal is Hermitian. -/
theorem realAxisMultiEdgeDiagonal_hermitian (m : ℕ) :
    Matrix.conjTranspose (realAxisMultiEdgeDiagonal m) =
      realAxisMultiEdgeDiagonal m := by
  classical
  ext u v
  by_cases huv : u = v
  · subst v
    simp [realAxisMultiEdgeDiagonal, Matrix.conjTranspose_apply]
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [realAxisMultiEdgeDiagonal, huv, hvu,
      Matrix.conjTranspose_apply]

/-- The arbitrary-axis multiedge operator is Hermitian. -/
theorem realAxisMultiEdgeOperator_hermitian
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.conjTranspose
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide) =
    realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide := by
  unfold realAxisMultiEdgeOperator
  rw [Matrix.conjTranspose_add,
    realAxisMultiEdgeDiagonal_hermitian,
    realAxisMultiEdgeAdjacency_hermitian]

/-- Every natural power of the multiedge operator is Hermitian. -/
theorem realAxisMultiEdgeOperator_pow_hermitian
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (n : ℕ) :
    Matrix.conjTranspose
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n) =
    realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        Matrix.conjTranspose
            (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^
              (n + 1)) =
            Matrix.conjTranspose
              (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide *
                realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n) := by
          rw [pow_succ']
        _ =
            Matrix.conjTranspose
                (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n) *
              Matrix.conjTranspose
                (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide) :=
          Matrix.conjTranspose_mul _ _
        _ =
            realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n *
              realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide := by
          rw [ih, realAxisMultiEdgeOperator_hermitian]
        _ =
            realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^
              (n + 1) := by
          rw [pow_succ]


/-- Every natural-power trace of the arbitrary-axis multiedge
operator is real. -/
theorem realAxisMultiEdgeOperator_trace_pow_real
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (n : ℕ) :
    star (Matrix.trace
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n)) =
    Matrix.trace
      (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n) := by
  classical
  calc
    star (Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n)) =
        Matrix.trace
          (Matrix.conjTranspose
            (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n)) :=
      (trace_conjTranspose_eq_star
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n)).symm
    _ = Matrix.trace
          (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ n) :=
      congrArg Matrix.trace
        (realAxisMultiEdgeOperator_pow_hermitian
          m angleOfSide axisOfFaceSide n)


theorem realAxisMultiEdgeDiagonal_mul_adjacency_trace_zero
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeDiagonal m *
        realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) = 0 := by
  classical
  simp [Matrix.trace, Matrix.mul_apply,
    realAxisMultiEdgeDiagonal,
    realAxisMultiEdgeAdjacency_diagonal]

theorem realAxisMultiEdgeAdjacency_mul_diagonal_trace_zero
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
        realAxisMultiEdgeDiagonal m) = 0 := by
  rw [Matrix.trace_mul_comm]
  exact realAxisMultiEdgeDiagonal_mul_adjacency_trace_zero
    m angleOfSide axisOfFaceSide

theorem realAxisMultiEdgeOperator_trace_two_split
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 2) =
      Matrix.trace (realAxisMultiEdgeDiagonal m *
        realAxisMultiEdgeDiagonal m) +
      Matrix.trace
        (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
          realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) := by
  classical
  let D := realAxisMultiEdgeDiagonal m
  let A := realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide
  have hDA : Matrix.trace (D * A) = 0 := by
    dsimp [D, A]
    exact realAxisMultiEdgeDiagonal_mul_adjacency_trace_zero
      m angleOfSide axisOfFaceSide
  have hAD : Matrix.trace (A * D) = 0 := by
    calc
      Matrix.trace (A * D) = Matrix.trace (D * A) :=
        Matrix.trace_mul_comm _ _
      _ = 0 := hDA
  have hexpand :
      (D + A) ^ 2 = D * D + D * A + A * D + A * A := by
    noncomm_ring
  change Matrix.trace ((D + A) ^ 2) =
    Matrix.trace (D * D) + Matrix.trace (A * A)
  calc
    Matrix.trace ((D + A) ^ 2) =
        Matrix.trace (D * D + D * A + A * D + A * A) := by
      rw [hexpand]
    _ = Matrix.trace (D * D) + Matrix.trace (A * A) := by
      simp [Matrix.trace_add, hDA, hAD]


/-- The squared degree-diagonal trace is twice the sum of squared
occurrence degrees over the geometric vertices. -/
theorem realAxisMultiEdgeDiagonal_trace_sq
    (m : ℕ) :
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeDiagonal m) =
      (2 : ℂ) *
        ∑ v : Vertex m,
          Complex.ofReal
            (realAxisMultiEdgeDegree m (vpt v) ^ 2) := by
  classical
  have htrace :
      Matrix.trace
          (realAxisMultiEdgeDiagonal m *
            realAxisMultiEdgeDiagonal m) =
        ∑ u : HilbertIndex m,
          (Complex.ofReal
            (realAxisMultiEdgeDegree m (realAxisHilbertPoint u))) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply,
      realAxisMultiEdgeDiagonal, pow_two]
  rw [htrace]
  simp only [HilbertIndex, Fintype.sum_prod_type]
  have hpoint (v : Vertex m) (s : C2) :
      realAxisHilbertPoint (v, s) = vpt v := rfl
  simp_rw [hpoint]
  simp only [Fin.sum_univ_two]
  simp only [← two_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Complex.ofReal_pow]


private def pdegCopyA (m : ℕ) (q : Point) : ℕ :=
  if q ∈ (vertexOrder m).toFinset then pdeg m q else 0

private def pdegCopyB (m : ℕ) (q : Point) : ℕ :=
  if 2 ^ m ≤ q.1 ∧
      (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset then
    pdeg m (q.1 - 2 ^ m, q.2) else 0

private def pdegCopyC (m : ℕ) (q : Point) : ℕ :=
  if 2 ^ m ≤ q.2 ∧
      (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset then
    pdeg m (q.1, q.2 - 2 ^ m) else 0

private theorem pdeg_corner_O (m : ℕ) :
    pdeg m (0, 0) = 2 := by
  rw [← realAxisMultiEdgeDegree_eq_pdeg m (0, 0) (corner00_mem m)]
  exact realAxisMultiEdgeDegree_corner_O m

private theorem pdeg_corner_X (m : ℕ) :
    pdeg m (2 ^ m, 0) = 2 := by
  rw [← realAxisMultiEdgeDegree_eq_pdeg m
    (2 ^ m, 0) (cornerX_mem m)]
  exact realAxisMultiEdgeDegree_corner_X m

private theorem pdeg_corner_Y (m : ℕ) :
    pdeg m (0, 2 ^ m) = 2 := by
  rw [← realAxisMultiEdgeDegree_eq_pdeg m
    (0, 2 ^ m) (cornerY_mem m)]
  exact realAxisMultiEdgeDegree_corner_Y m

private theorem pdeg_square_copy_A (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (pdegCopyA m q) ^ 2) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
  rw [sum_succ_A]
  · apply Finset.sum_congr rfl
    intro q hq
    simp [pdegCopyA, hq]
  · intro q hq hnot
    simp [pdegCopyA, hnot]

private theorem pdeg_square_copy_B (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (pdegCopyB m q) ^ 2) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
  rw [sum_succ_B]
  · apply Finset.sum_congr rfl
    intro q hq
    simp only [shiftPoint]
    have hle : 2 ^ m ≤ q.1 + 2 ^ m := by omega
    have hsub : q.1 + 2 ^ m - 2 ^ m = q.1 := by omega
    simp [pdegCopyB, hle, hsub, hq]
  · intro q hq hnot
    by_cases hle : 2 ^ m ≤ q.1
    · by_cases hmem :
          (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
      · exfalso
        apply hnot
        rw [Finset.mem_image]
        refine ⟨(q.1 - 2 ^ m, q.2), hmem, ?_⟩
        simp only [shiftPoint]
        ext <;> simp; omega
      · simp [pdegCopyB, hle, hmem]
    · simp [pdegCopyB, hle]

private theorem pdeg_square_copy_C (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (pdegCopyC m q) ^ 2) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
  rw [sum_succ_C]
  · apply Finset.sum_congr rfl
    intro q hq
    simp only [shiftPoint]
    have hle : 2 ^ m ≤ q.2 + 2 ^ m := by omega
    have hsub : q.2 + 2 ^ m - 2 ^ m = q.2 := by omega
    simp [pdegCopyC, hle, hsub, hq]
  · intro q hq hnot
    by_cases hle : 2 ^ m ≤ q.2
    · by_cases hmem :
          (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
      · exfalso
        apply hnot
        rw [Finset.mem_image]
        refine ⟨(q.1, q.2 - 2 ^ m), hmem, ?_⟩
        simp only [shiftPoint]
        ext <;> simp; omega
      · simp [pdegCopyC, hle, hmem]
    · simp [pdegCopyC, hle]

private theorem pdeg_square_cross_AB (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      pdegCopyA m q * pdegCopyB m q) = 4 := by
  classical
  let s : ℕ := 2 ^ m
  have hcorner : (s, 0) ∈ (vertexOrder (m + 1)).toFinset := by
    apply V_subset_succ
    exact List.mem_toFinset.mpr (by simpa [s] using cornerX_mem m)
  rw [Finset.sum_eq_single (s, 0)]
  · have hA : pdegCopyA m (s, 0) = 2 := by
      simp [pdegCopyA, s, pdeg_corner_X, cornerX_mem]
    have hB : pdegCopyB m (s, 0) = 2 := by
      simp [pdegCopyB, s, pdeg_corner_O, corner00_mem]
    simp [hA, hB]
  · intro q hq hne
    by_cases ha : q ∈ (vertexOrder m).toFinset
    · by_cases hle : s ≤ q.1
      · by_cases hmem :
            (q.1 - s, q.2) ∈ (vertexOrder m).toFinset
        · have hbound : q.1 + q.2 ≤ s := by
            simpa [s] using
              vertexOrder_sum_le m q (List.mem_toFinset.mp ha)
          have hcoord : q = (s, 0) := by
            rcases q with ⟨x, y⟩
            apply Prod.ext <;> omega
          exact (hne hcoord).elim
        · simp [pdegCopyA, pdegCopyB, ha, s, hle, hmem]
      · simp [pdegCopyA, pdegCopyB, ha, s, hle]
    · simp [pdegCopyA, ha]
  · intro hnot
    exact (hnot hcorner).elim

private theorem pdeg_square_cross_AC (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      pdegCopyA m q * pdegCopyC m q) = 4 := by
  classical
  let s : ℕ := 2 ^ m
  have hcorner : (0, s) ∈ (vertexOrder (m + 1)).toFinset := by
    apply V_subset_succ
    exact List.mem_toFinset.mpr (by simpa [s] using cornerY_mem m)
  rw [Finset.sum_eq_single (0, s)]
  · have hA : pdegCopyA m (0, s) = 2 := by
      simp [pdegCopyA, s, pdeg_corner_Y, cornerY_mem]
    have hC : pdegCopyC m (0, s) = 2 := by
      simp [pdegCopyC, s, pdeg_corner_O, corner00_mem]
    simp [hA, hC]
  · intro q hq hne
    by_cases ha : q ∈ (vertexOrder m).toFinset
    · by_cases hle : s ≤ q.2
      · by_cases hmem :
            (q.1, q.2 - s) ∈ (vertexOrder m).toFinset
        · have hbound : q.1 + q.2 ≤ s := by
            simpa [s] using
              vertexOrder_sum_le m q (List.mem_toFinset.mp ha)
          have hcoord : q = (0, s) := by
            rcases q with ⟨x, y⟩
            apply Prod.ext <;> omega
          exact (hne hcoord).elim
        · simp [pdegCopyA, pdegCopyC, ha, s, hle, hmem]
      · simp [pdegCopyA, pdegCopyC, ha, s, hle]
    · simp [pdegCopyA, ha]
  · intro hnot
    exact (hnot hcorner).elim

private theorem pdeg_square_cross_BC (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      pdegCopyB m q * pdegCopyC m q) = 4 := by
  classical
  let s : ℕ := 2 ^ m
  have hcorner : (s, s) ∈ (vertexOrder (m + 1)).toFinset := by
    apply List.mem_toFinset.mpr
    rw [mem_vertexOrder_succ_iff]
    exact Or.inr (Or.inl
      (List.mem_map.mpr
        ⟨(0, s), by simpa [s] using cornerY_mem m, by simp [shiftPoint, s]⟩))
  rw [Finset.sum_eq_single (s, s)]
  · have hB : pdegCopyB m (s, s) = 2 := by
      simp [pdegCopyB, s, pdeg_corner_Y, cornerY_mem]
    have hC : pdegCopyC m (s, s) = 2 := by
      simp [pdegCopyC, s, pdeg_corner_X, cornerX_mem]
    simp [hB, hC]
  · intro q hq hne
    by_cases hleB : s ≤ q.1
    · by_cases hmemB :
          (q.1 - s, q.2) ∈ (vertexOrder m).toFinset
      · by_cases hleC : s ≤ q.2
        · by_cases hmemC :
              (q.1, q.2 - s) ∈ (vertexOrder m).toFinset
          · have hbound :
                (q.1 - s) + q.2 ≤ s := by
              simpa [s] using
                vertexOrder_sum_le m (q.1 - s, q.2)
                  (List.mem_toFinset.mp hmemB)
            have hcoord : q = (s, s) := by
              rcases q with ⟨x, y⟩
              apply Prod.ext <;> omega
            exact (hne hcoord).elim
          · simp [pdegCopyB, pdegCopyC, s,
              hleB, hmemB, hleC, hmemC]
        · simp [pdegCopyB, pdegCopyC, s, hleB, hmemB, hleC]
      · simp [pdegCopyB, pdegCopyC, s, hleB, hmemB]
    · simp [pdegCopyB, pdegCopyC, s, hleB]
  · intro hnot
    exact (hnot hcorner).elim

theorem pdeg_square_sum_succ (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (pdeg (m + 1) q) ^ 2) =
    3 * (∑ q ∈ (vertexOrder m).toFinset,
      (pdeg m q) ^ 2) + 24 := by
  classical
  let S := (vertexOrder (m + 1)).toFinset
  let A := pdegCopyA m
  let B := pdegCopyB m
  let C := pdegCopyC m
  have hdecomp (q : Point) :
      pdeg (m + 1) q = A q + B q + C q := by
    simpa [A, B, C, pdegCopyA, pdegCopyB, pdegCopyC] using
      pdeg_succ m q
  have hExpand :
      (∑ q ∈ S, (A q + B q + C q) ^ 2) =
        (∑ q ∈ S, (A q) ^ 2) +
        (∑ q ∈ S, (B q) ^ 2) +
        (∑ q ∈ S, (C q) ^ 2) +
        2 * ((∑ q ∈ S, A q * B q) +
          (∑ q ∈ S, A q * C q) +
          (∑ q ∈ S, B q * C q)) := by
    calc
      _ = ∑ q ∈ S,
          ((A q) ^ 2 + (B q) ^ 2 + (C q) ^ 2 +
            2 * (A q * B q + A q * C q + B q * C q)) := by
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA :
      (∑ q ∈ S, (A q) ^ 2) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
    simpa [S, A] using pdeg_square_copy_A m
  have hB :
      (∑ q ∈ S, (B q) ^ 2) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
    simpa [S, B] using pdeg_square_copy_B m
  have hC :
      (∑ q ∈ S, (C q) ^ 2) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 2 := by
    simpa [S, C] using pdeg_square_copy_C m
  have hAB :
      (∑ q ∈ S, A q * B q) = 4 := by
    simpa [S, A, B] using pdeg_square_cross_AB m
  have hAC :
      (∑ q ∈ S, A q * C q) = 4 := by
    simpa [S, A, C] using pdeg_square_cross_AC m
  have hBC :
      (∑ q ∈ S, B q * C q) = 4 := by
    simpa [S, B, C] using pdeg_square_cross_BC m
  calc
    _ = ∑ q ∈ S, (A q + B q + C q) ^ 2 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hdecomp q]
    _ = (∑ q ∈ S, (A q) ^ 2) +
        (∑ q ∈ S, (B q) ^ 2) +
        (∑ q ∈ S, (C q) ^ 2) +
        2 * ((∑ q ∈ S, A q * B q) +
          (∑ q ∈ S, A q * C q) +
          (∑ q ∈ S, B q * C q)) := hExpand
    _ = 3 * (∑ q ∈ (vertexOrder m).toFinset,
          (pdeg m q) ^ 2) + 24 := by
      rw [hA, hB, hC, hAB, hAC, hBC]
      ring

theorem pdeg_square_sum_closed_form (m : ℕ) :
    (∑ q ∈ (vertexOrder m).toFinset,
      (pdeg m q) ^ 2) = 24 * 3 ^ m - 12 := by
  induction m with
  | zero =>
      decide
  | succ m ih =>
      rw [pdeg_square_sum_succ, ih, pow_succ]
      have hpow : 0 < 3 ^ m :=
        pow_pos (by decide : 0 < (3 : ℕ)) m
      omega


theorem realAxisMultiEdgeDiagonal_trace_sq_closed_form (m : ℕ) :
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeDiagonal m) =
      (48 * (3 : ℂ) ^ m - 24) := by
  rw [realAxisMultiEdgeDiagonal_trace_sq]
  have hsum :
      (∑ v : Vertex m,
        realAxisMultiEdgeDegree m (vpt v) ^ 2) =
      24 * 3 ^ m - 12 := by
    calc
      _ = ∑ v : Vertex m, (pdeg m (vpt v)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [realAxisMultiEdgeDegree_eq_pdeg m (vpt v) (vpt_mem v)]
      _ = ∑ p ∈ (vertexOrder m).toFinset, (pdeg m p) ^ 2 :=
        sum_vertex_eq_sum_points (fun p : Point => (pdeg m p) ^ 2)
      _ = 24 * 3 ^ m - 12 :=
        pdeg_square_sum_closed_form m
  have hsumC :
      (∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2)) =
      (24 * (3 : ℂ) ^ m - 12) := by
    calc
      _ = (∑ v : Vertex m,
          (realAxisMultiEdgeDegree m (vpt v) ^ 2 : ℂ)) := by
        simp
      _ = ((∑ v : Vertex m,
          realAxisMultiEdgeDegree m (vpt v) ^ 2 : ℕ) : ℂ) := by
        simp
      _ = ((24 * 3 ^ m - 12 : ℕ) : ℂ) := by
        rw [hsum]
      _ = 24 * (3 : ℂ) ^ m - 12 := by
        have hp : 0 < 3 ^ m :=
          pow_pos (by decide : 0 < (3 : ℕ)) m
        have h12 : 12 ≤ 24 * 3 ^ m := by omega
        rw [Nat.cast_sub h12]
        push_cast
        ring
  rw [hsumC]
  ring


set_option maxHeartbeats 1000000

theorem realAxisFaceSideBlock_trace_sq
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side) = 4 := by
  classical
  let e := realAxisFaceSideEdge f side
  let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side
  have hedge :
      EdgeB m e.1.1 e.1.2 e.2.1 e.2.2 = true := by
    simpa [e] using realAxisFaceSideEdge_adjacent m f hf side
  have hends := EdgeB_mem m e.1.1 e.1.2 e.2.1 e.2.2 hedge
  have he1 : e.1 ∈ vertexOrder m :=
    (mem_vertexOrder_iff m e.1).mpr hends.1
  have he2 : e.2 ∈ vertexOrder m :=
    (mem_vertexOrder_iff m e.2).mpr hends.2
  obtain ⟨a, ha⟩ := exists_vpt he1
  obtain ⟨b, hb⟩ := exists_vpt he2
  have hab : a ≠ b := by
    intro h
    apply realAxisFaceSideEdge_ne m f hf side
    calc
      e.1 = vpt a := ha.symm
      _ = vpt b := by rw [h]
      _ = e.2 := hb
  have hba : b ≠ a := Ne.symm hab
  have hunitary : U * Matrix.conjTranspose U = 1 := by
    simpa [U, realAxisFaceSideRotation] using
      realAxisRotation_unitary (axisOfFaceSide f side) (angleOfSide side)
  have hunitaryLeft : Matrix.conjTranspose U * U = 1 := by
    simpa [U, realAxisFaceSideRotation] using
      realAxisRotation_unitary_left
        (axisOfFaceSide f side) (angleOfSide side)
  have hpoint (v : Vertex m) (s : C2) :
      realAxisHilbertPoint (v, s) = vpt v := rfl
  have hblock (v w : Vertex m) :
      spinBlock B v w =
        if v = a ∧ w = b then -U
        else if v = b ∧ w = a then -Matrix.conjTranspose U
        else 0 := by
    ext i j
    change
      (if realAxisHilbertPoint (v, i) =
            realAxisHilbertPoint (w, j) then (0 : ℂ)
       else if realAxisHilbertPoint (v, i) = e.1 ∧
            realAxisHilbertPoint (w, j) = e.2 then -(U i j)
       else if realAxisHilbertPoint (v, i) = e.2 ∧
            realAxisHilbertPoint (w, j) = e.1 then
              -((Matrix.conjTranspose U) i j)
       else 0) =
      (if v = a ∧ w = b then -U
       else if v = b ∧ w = a then -Matrix.conjTranspose U
       else 0) i j
    simp only [hpoint]
    have hvA : vpt v = e.1 ↔ v = a := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt v = e.1 := h
          _ = vpt a := ha.symm
      · intro h
        cases h
        exact ha
    have hvB : vpt v = e.2 ↔ v = b := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt v = e.2 := h
          _ = vpt b := hb.symm
      · intro h
        cases h
        exact hb
    have hwA : vpt w = e.1 ↔ w = a := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt w = e.1 := h
          _ = vpt a := ha.symm
      · intro h
        cases h
        exact ha
    have hwB : vpt w = e.2 ↔ w = b := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt w = e.2 := h
          _ = vpt b := hb.symm
      · intro h
        cases h
        exact hb
    by_cases hEq : v = w
    · subst w
      have hAB : ¬ (v = a ∧ v = b) := by
        rintro ⟨hva, hvb⟩
        exact hab (hva.symm.trans hvb)
      have hBA : ¬ (v = b ∧ v = a) := by
        rintro ⟨hvb, hva⟩
        exact hba (hvb.symm.trans hva)
      simp [hAB, hBA, Matrix.ite_apply, Matrix.neg_apply,
        Matrix.conjTranspose_apply]
    · have hpq : vpt v ≠ vpt w := by
        intro h
        exact hEq (vpt_injective m h)
      simp [hpq, hvA, hvB, hwA, hwB, Matrix.ite_apply,
        Matrix.neg_apply, Matrix.conjTranspose_apply]
  have hdiagBlock (v : Vertex m) :
      spinBlock (B * B) v v =
        if v = a then (1 : Matrix C2 C2 ℂ)
        else if v = b then 1 else 0 := by
    rw [spinBlock_mul]
    by_cases hva : v = a
    · subst v
      rw [Finset.sum_eq_single b]
      · have hAb : spinBlock B a b = -U := by
          simpa [hab] using hblock a b
        have hBa : spinBlock B b a =
            -Matrix.conjTranspose U := by
          simpa [hab] using hblock b a
        rw [hAb, hBa]
        calc
          (-U) * (-Matrix.conjTranspose U) =
              U * Matrix.conjTranspose U := by noncomm_ring
          _ = if a = a then (1 : Matrix C2 C2 ℂ)
                else if a = b then 1 else 0 := by
            simpa [hab] using hunitary
      · intro x hx hxb
        have hleft : spinBlock B a x = 0 := by
          rw [hblock a x]
          simp [hxb, hab]
        have hright : spinBlock B x a = 0 := by
          rw [hblock x a]
          simp [hxb, hab]
        rw [hleft, hright]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ b)).elim
    · by_cases hvb : v = b
      · subst v
        rw [Finset.sum_eq_single a]
        · have hBa : spinBlock B b a =
            -Matrix.conjTranspose U := by
              simpa [hab] using hblock b a
          have hAb : spinBlock B a b = -U := by
            simpa [hab] using hblock a b
          rw [hBa, hAb]
          calc
            (-Matrix.conjTranspose U) * (-U) =
                Matrix.conjTranspose U * U := by noncomm_ring
            _ = if b = a then (1 : Matrix C2 C2 ℂ)
                  else if b = b then 1 else 0 := by
              simpa [hba] using hunitaryLeft
        · intro x hx hxa
          have hleft : spinBlock B b x = 0 := by
            rw [hblock b x]
            simp [hxa, hba]
          have hright : spinBlock B x b = 0 := by
            rw [hblock x b]
            simp [hxa, hba]
          rw [hleft, hright]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      · simp only [if_neg hva, if_neg hvb]
        have hleft : ∀ x : Vertex m, spinBlock B v x = 0 := by
          intro x
          rw [hblock v x]
          simp [hva, hvb]
        have hright : ∀ x : Vertex m, spinBlock B x v = 0 := by
          intro x
          rw [hblock x v]
          simp [hva, hvb]
        simp [hleft, hright]
  have htraceBlock (v : Vertex m) :
      Matrix.trace (spinBlock (B * B) v v) =
        if v = a then (2 : ℂ) else if v = b then 2 else 0 := by
    rw [hdiagBlock]
    by_cases hva : v = a
    · simp [hva]
    · by_cases hvb : v = b
      · simp [hva, hvb, hba]
      · simp [hva, hvb]
  have hsplit (v : Vertex m) :
      (if v = a then (2 : ℂ) else if v = b then 2 else 0) =
        (if v = a then 2 else 0) + (if v = b then 2 else 0) := by
    by_cases hva : v = a
    · simp [hva, hab]
    · by_cases hvb : v = b
      · simp [hva, hvb, hba]
      · simp [hva, hvb]
  have hsumA :
      (∑ v : Vertex m, if v = a then (2 : ℂ) else 0) = 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro v hv hva
      simp [hva]
    · intro hnot
      exact (hnot (Finset.mem_univ a)).elim
  have hsumB :
      (∑ v : Vertex m, if v = b then (2 : ℂ) else 0) = 2 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro v hv hvb
      simp [hvb]
    · intro hnot
      exact (hnot (Finset.mem_univ b)).elim
  calc
    Matrix.trace (B * B) =
        ∑ v : Vertex m, Matrix.trace (spinBlock (B * B) v v) := by
      simp [Matrix.trace, HilbertIndex, Fintype.sum_prod_type, spinBlock]
    _ = ∑ v : Vertex m,
          (if v = a then (2 : ℂ) else if v = b then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact htraceBlock v
    _ = (∑ v : Vertex m, if v = a then (2 : ℂ) else 0) +
        (∑ v : Vertex m, if v = b then (2 : ℂ) else 0) := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
    _ = 4 := by rw [hsumA, hsumB]; norm_num

private theorem realAxisFaceSideBlock_spinBlock
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    ∃ a b : Vertex m,
      vpt a = (realAxisFaceSideEdge f side).1 ∧
      vpt b = (realAxisFaceSideEdge f side).2 ∧
      a ≠ b ∧
      ∀ v w : Vertex m,
        spinBlock
          (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side) v w =
          if v = a ∧ w = b then
            -realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
          else if v = b ∧ w = a then
            -Matrix.conjTranspose
              (realAxisFaceSideRotation angleOfSide axisOfFaceSide f side)
          else 0 := by
  classical
  let e := realAxisFaceSideEdge f side
  let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side
  have hedge :
      EdgeB m e.1.1 e.1.2 e.2.1 e.2.2 = true := by
    simpa [e] using realAxisFaceSideEdge_adjacent m f hf side
  have hends := EdgeB_mem m e.1.1 e.1.2 e.2.1 e.2.2 hedge
  have he1 : e.1 ∈ vertexOrder m :=
    (mem_vertexOrder_iff m e.1).mpr hends.1
  have he2 : e.2 ∈ vertexOrder m :=
    (mem_vertexOrder_iff m e.2).mpr hends.2
  obtain ⟨a, ha⟩ := exists_vpt he1
  obtain ⟨b, hb⟩ := exists_vpt he2
  have hab : a ≠ b := by
    intro h
    apply realAxisFaceSideEdge_ne m f hf side
    calc
      e.1 = vpt a := ha.symm
      _ = vpt b := by rw [h]
      _ = e.2 := hb
  have hblock (v w : Vertex m) :
      spinBlock B v w =
        if v = a ∧ w = b then -U
        else if v = b ∧ w = a then -Matrix.conjTranspose U
        else 0 := by
    ext i j
    change
      (if realAxisHilbertPoint (v, i) =
            realAxisHilbertPoint (w, j) then (0 : ℂ)
       else if realAxisHilbertPoint (v, i) = e.1 ∧
            realAxisHilbertPoint (w, j) = e.2 then -(U i j)
       else if realAxisHilbertPoint (v, i) = e.2 ∧
            realAxisHilbertPoint (w, j) = e.1 then
              -((Matrix.conjTranspose U) i j)
       else 0) =
      (if v = a ∧ w = b then -U
       else if v = b ∧ w = a then -Matrix.conjTranspose U
       else 0) i j
    have hpoint (v : Vertex m) (s : C2) :
        realAxisHilbertPoint (v, s) = vpt v := rfl
    simp only [hpoint, Matrix.ite_apply]
    have hvA : vpt v = e.1 ↔ v = a := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt v = e.1 := h
          _ = vpt a := ha.symm
      · intro h
        cases h
        exact ha
    have hvB : vpt v = e.2 ↔ v = b := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt v = e.2 := h
          _ = vpt b := hb.symm
      · intro h
        cases h
        exact hb
    have hwA : vpt w = e.1 ↔ w = a := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt w = e.1 := h
          _ = vpt a := ha.symm
      · intro h
        cases h
        exact ha
    have hwB : vpt w = e.2 ↔ w = b := by
      constructor
      · intro h
        apply vpt_injective m
        calc
          vpt w = e.2 := h
          _ = vpt b := hb.symm
      · intro h
        cases h
        exact hb
    have hvw : vpt v = vpt w ↔ v = w := by
      constructor
      · intro h
        exact vpt_injective m h
      · intro h
        cases h
        rfl
    by_cases hEq : v = w
    · subst w
      have hAB : ¬ (v = a ∧ v = b) := by
        rintro ⟨hva, hvb⟩
        exact hab (hva.symm.trans hvb)
      have hBA : ¬ (v = b ∧ v = a) := by
        rintro ⟨hvb, hva⟩
        exact hab (hva.symm.trans hvb)
      simp [hAB, hBA, Matrix.conjTranspose_apply]
    · have hpq : vpt v ≠ vpt w := by
        intro h
        exact hEq (vpt_injective m h)
      simp [hpq, hvA, hvB, hwA, hwB, Matrix.conjTranspose_apply]
  exact ⟨a, b, ha, hb, hab, by
    intro v w
    simpa [B, U, realAxisFaceSideRotation] using hblock v w⟩

theorem realAxisFaceSideBlock_square_spinBlock_diagonal
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    ∃ a b : Vertex m,
      vpt a = (realAxisFaceSideEdge f side).1 ∧
      vpt b = (realAxisFaceSideEdge f side).2 ∧
      a ≠ b ∧
      ∀ v : Vertex m,
        spinBlock
          (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side *
           realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side) v v =
          if v = a then 1 else if v = b then 1 else 0 := by
  classical
  let e := realAxisFaceSideEdge f side
  let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f side
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side
  obtain ⟨a, b, ha, hb, hab, hB⟩ :=
    realAxisFaceSideBlock_spinBlock m angleOfSide
      axisOfFaceSide f hf side
  have hba : b ≠ a := Ne.symm hab
  have hunitary : U * Matrix.conjTranspose U = 1 := by
    simpa [U] using
      realAxisFaceSideRotation_unitary angleOfSide axisOfFaceSide f side
  have hunitaryLeft : Matrix.conjTranspose U * U = 1 := by
    simpa [U, realAxisFaceSideRotation] using
      realAxisRotation_unitary_left
        (axisOfFaceSide f side) (angleOfSide side)
  have hdiag (v : Vertex m) :
      spinBlock (B * B) v v =
        if v = a then (1 : Matrix C2 C2 ℂ)
        else if v = b then 1 else 0 := by
    rw [spinBlock_mul]
    by_cases hva : v = a
    · subst v
      rw [Finset.sum_eq_single b]
      · have hAb : spinBlock B a b = -U := by
          simpa [hab] using hB a b
        have hBa : spinBlock B b a =
            -Matrix.conjTranspose U := by
          simpa [hab] using hB b a
        rw [hAb, hBa]
        calc
          (-U) * (-Matrix.conjTranspose U) =
              U * Matrix.conjTranspose U := by noncomm_ring
          _ = if a = a then (1 : Matrix C2 C2 ℂ)
                else if a = b then 1 else 0 := by
            simp [hunitary, hab]
      · intro x hx hxb
        have hleft : spinBlock B a x = 0 := by
          rw [hB a x]
          simp [hxb, hab]
        have hright : spinBlock B x a = 0 := by
          rw [hB x a]
          simp [hxb, hab]
        rw [hleft, hright]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ b)).elim
    · by_cases hvb : v = b
      · subst v
        rw [Finset.sum_eq_single a]
        · have hBa : spinBlock B b a =
            -Matrix.conjTranspose U := by
              simpa [hab] using hB b a
          have hAb : spinBlock B a b = -U := by
            simpa [hab] using hB a b
          rw [hBa, hAb]
          calc
            (-Matrix.conjTranspose U) * (-U) =
                Matrix.conjTranspose U * U := by noncomm_ring
            _ = if b = a then (1 : Matrix C2 C2 ℂ)
                  else if b = b then 1 else 0 := by
              simp [hunitaryLeft, hba]
        · intro x hx hxa
          have hleft : spinBlock B b x = 0 := by
            rw [hB b x]
            simp [hxa, hba]
          have hright : spinBlock B x b = 0 := by
            rw [hB x b]
            simp [hxa, hba]
          rw [hleft, hright]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      · simp only [if_neg hva, if_neg hvb]
        have hleft : ∀ x : Vertex m, spinBlock B v x = 0 := by
          intro x
          rw [hB v x]
          simp [hva, hvb]
        have hright : ∀ x : Vertex m, spinBlock B x v = 0 := by
          intro x
          rw [hB x v]
          simp [hva, hvb]
        simp [hleft, hright]
  exact ⟨a, b, ha, hb, hab, hdiag⟩

theorem realAxisFaceSideBlock_cross_spinBlock_diagonal
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f g : Face)
    (hf : f ∈ facesExact m) (hg : g ∈ facesExact m)
    (s t : Fin 3)
    (hIndex : (f, s) ≠ (g, t))
    (v : Vertex m) :
    spinBlock
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f s *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide g t) v v = 0 := by
  classical
  let e := realAxisFaceSideEdge f s
  let z := realAxisFaceSideEdge g t
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f s
  let C := realAxisFaceSideBlock m angleOfSide axisOfFaceSide g t
  obtain ⟨a, b, ha, hb, hab, hB⟩ :=
    realAxisFaceSideBlock_spinBlock m angleOfSide
      axisOfFaceSide f hf s
  obtain ⟨c, d, hc, hd, hcd, hC⟩ :=
    realAxisFaceSideBlock_spinBlock m angleOfSide
      axisOfFaceSide g hg t
  have hneEdge : e ≠ z := by
    intro h
    obtain ⟨hfg, hst⟩ :=
      realAxisFaceSideEdge_injective m hf hg h
    exact hIndex (Prod.ext hfg hst)
  have heMem : e ∈ realAxisAllFaceSideEdges m := by
    unfold realAxisAllFaceSideEdges
    apply List.mem_flatMap.mpr
    refine ⟨f, hf, ?_⟩
    fin_cases s <;> simp [e, realAxisFaceSideEdges, realAxisFaceSideEdge]
  have hzMem : z ∈ realAxisAllFaceSideEdges m := by
    unfold realAxisAllFaceSideEdges
    apply List.mem_flatMap.mpr
    refine ⟨g, hg, ?_⟩
    fin_cases t <;> simp [z, realAxisFaceSideEdges, realAxisFaceSideEdge]
  have hEdgeNe : e.1 ≠ e.2 := by
    simpa [e] using realAxisFaceSideEdge_ne m f hf s
  have hneReverse : e ≠ (z.2, z.1) := by
    intro hrev
    have hSame : e.1 = z.2 ∧ e.2 = z.1 :=
      ⟨congrArg Prod.fst hrev, congrArg Prod.snd hrev⟩
    have hUnique :=
      realAxisAllFaceSideEdges_undirected_unique
        m e z heMem hzMem (Or.inr hSame)
    apply hEdgeNe
    calc
      e.1 = z.2 := hSame.1
      _ = e.2 := (congrArg Prod.snd hUnique).symm
  have hneSameVertices : ¬ (a = c ∧ b = d) := by
    intro h
    apply hneEdge
    apply Prod.ext
    · exact ha.symm.trans ((congrArg vpt h.1).trans hc)
    · exact hb.symm.trans ((congrArg vpt h.2).trans hd)
  have hneReverseVertices : ¬ (a = d ∧ b = c) := by
    intro h
    apply hneReverse
    apply Prod.ext
    · exact ha.symm.trans ((congrArg vpt h.1).trans hd)
    · exact hb.symm.trans ((congrArg vpt h.2).trans hc)
  have hterm (x y : Vertex m) :
      spinBlock (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f s) x y *
      spinBlock (realAxisFaceSideBlock m angleOfSide axisOfFaceSide g t) y x = 0 := by
    change spinBlock B x y * spinBlock C y x = 0
    rw [hB x y, hC y x]
    by_cases h1 : x = a ∧ y = b
    · have hForward : ¬ (b = c ∧ a = d) := by
        intro h
        exact hneReverseVertices ⟨h.2, h.1⟩
      have hBackward : ¬ (b = d ∧ a = c) := by
        intro h
        exact hneSameVertices ⟨h.2, h.1⟩
      simp [h1, hForward, hBackward]
    · by_cases h2 : x = b ∧ y = a
      · have hForward : ¬ (a = c ∧ b = d) :=
          hneSameVertices
        have hBackward : ¬ (a = d ∧ b = c) :=
          hneReverseVertices
        simp [h1, h2, hForward, hBackward]
      · simp [h1, h2]
  rw [spinBlock_mul]
  apply Finset.sum_eq_zero
  intro x hx
  exact hterm v x

theorem realAxisFaceSideBlock_cross_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f g : Face)
    (hf : f ∈ facesExact m) (hg : g ∈ facesExact m)
    (s t : Fin 3)
    (hIndex : (f, s) ≠ (g, t)) :
    Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f s *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide g t) = 0 := by
  classical
  let e := realAxisFaceSideEdge f s
  let z := realAxisFaceSideEdge g t
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f s
  let C := realAxisFaceSideBlock m angleOfSide axisOfFaceSide g t
  let U := realAxisFaceSideRotation angleOfSide axisOfFaceSide f s
  let V := realAxisFaceSideRotation angleOfSide axisOfFaceSide g t
  obtain ⟨a, b, ha, hb, hab, hB⟩ :=
    realAxisFaceSideBlock_spinBlock m angleOfSide
      axisOfFaceSide f hf s
  obtain ⟨c, d, hc, hd, hcd, hC⟩ :=
    realAxisFaceSideBlock_spinBlock m angleOfSide
      axisOfFaceSide g hg t
  have hneEdge : e ≠ z := by
    intro h
    obtain ⟨hfg, hst⟩ :=
      realAxisFaceSideEdge_injective m hf hg h
    exact hIndex (Prod.ext hfg hst)
  have heMem : e ∈ realAxisAllFaceSideEdges m := by
    unfold realAxisAllFaceSideEdges
    apply List.mem_flatMap.mpr
    refine ⟨f, hf, ?_⟩
    fin_cases s <;> simp [e, realAxisFaceSideEdges, realAxisFaceSideEdge]
  have hzMem : z ∈ realAxisAllFaceSideEdges m := by
    unfold realAxisAllFaceSideEdges
    apply List.mem_flatMap.mpr
    refine ⟨g, hg, ?_⟩
    fin_cases t <;> simp [z, realAxisFaceSideEdges, realAxisFaceSideEdge]
  have hEdgeNe : e.1 ≠ e.2 := by
    simpa [e] using realAxisFaceSideEdge_ne m f hf s
  have hneReverse : e ≠ (z.2, z.1) := by
    intro hrev
    have hSame : e.1 = z.2 ∧ e.2 = z.1 :=
      ⟨congrArg Prod.fst hrev, congrArg Prod.snd hrev⟩
    have hUnique :=
      realAxisAllFaceSideEdges_undirected_unique
        m e z heMem hzMem (Or.inr hSame)
    apply hEdgeNe
    calc
      e.1 = z.2 := hSame.1
      _ = e.2 := (congrArg Prod.snd hUnique).symm
  have hneSameVertices : ¬ (a = c ∧ b = d) := by
    intro h
    apply hneEdge
    apply Prod.ext
    · exact ha.symm.trans ((congrArg vpt h.1).trans hc)
    · exact hb.symm.trans ((congrArg vpt h.2).trans hd)
  have hneReverseVertices : ¬ (a = d ∧ b = c) := by
    intro h
    apply hneReverse
    apply Prod.ext
    · exact ha.symm.trans ((congrArg vpt h.1).trans hd)
    · exact hb.symm.trans ((congrArg vpt h.2).trans hc)
  have hterm (v x : Vertex m) :
      spinBlock B v x * spinBlock C x v = 0 := by
    rw [hB v x, hC x v]
    by_cases h1 : v = a ∧ x = b
    · have hForward : ¬ (b = c ∧ a = d) := by
        intro h
        exact hneReverseVertices ⟨h.2, h.1⟩
      have hBackward : ¬ (b = d ∧ a = c) := by
        intro h
        exact hneSameVertices ⟨h.2, h.1⟩
      simp [h1, hForward, hBackward]
    · by_cases h2 : v = b ∧ x = a
      · have hForward : ¬ (a = c ∧ b = d) :=
          hneSameVertices
        have hBackward : ¬ (a = d ∧ b = c) :=
          hneReverseVertices
        simp [h1, h2, hForward, hBackward]
      · simp [h1, h2]
  have hdiag (v : Vertex m) :
      spinBlock (B * C) v v = 0 := by
    rw [spinBlock_mul]
    simp_rw [hterm v]
    simp
  calc
    Matrix.trace (B * C) =
        ∑ v : Vertex m, Matrix.trace (spinBlock (B * C) v v) := by
      simp [Matrix.trace, HilbertIndex, Fintype.sum_prod_type, spinBlock]
    _ = 0 := by simp [hdiag, Matrix.trace]


private def realAxisMultiEdgeSideIndices (m : ℕ) :
    List (Face × Fin 3) :=
  (facesExact m).flatMap fun f => [(f, 0), (f, 1), (f, 2)]

private noncomputable def realAxisMultiEdgeSideBlockAt
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (x : Face × Fin 3) :
    Matrix (HilbertIndex m) (HilbertIndex m) ℂ :=
  realAxisFaceSideBlock m angleOfSide axisOfFaceSide x.1 x.2

private theorem realAxisMultiEdgeSideIndices_map_edges (m : ℕ) :
    (realAxisMultiEdgeSideIndices m).map
      (fun x => realAxisFaceSideEdge x.1 x.2) =
    realAxisAllFaceSideEdges m := by
  unfold realAxisMultiEdgeSideIndices realAxisAllFaceSideEdges
  rw [List.map_flatMap]
  rfl


private theorem realAxisMultiEdgeSideIndices_face_mem
    (m : ℕ) {x : Face × Fin 3}
    (hx : x ∈ realAxisMultiEdgeSideIndices m) :
    x.1 ∈ facesExact m := by
  rcases List.mem_flatMap.mp hx with ⟨f, hf, hside⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hside
  rcases hside with h | h | h <;> cases h
  all_goals
    change f ∈ facesExact m
    exact hf


private theorem list_nodup_of_map_nodup_injOn
    {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      l.Nodup := by
  intro l
  induction l with
  | nil =>
      intro hmap hinj
      simp
  | cons a l ih =>
      intro hmap hinj
      have hparts := List.nodup_cons.mp hmap
      apply List.nodup_cons.mpr
      constructor
      · intro ha
        have hfa : f a ∈ l.map f :=
          List.mem_map.mpr ⟨a, ha, rfl⟩
        exact hparts.1 hfa
      · apply ih hparts.2
        intro x hx y hy hxy
        exact hinj x (by simp [hx]) y (by simp [hy]) hxy

private theorem realAxisMultiEdgeSideIndices_nodup (m : ℕ) :
    (realAxisMultiEdgeSideIndices m).Nodup := by
  apply list_nodup_of_map_nodup_injOn
    (fun x : Face × Fin 3 => realAxisFaceSideEdge x.1 x.2)
  · rw [realAxisMultiEdgeSideIndices_map_edges]
    exact realAxisAllFaceSideEdges_nodup m
  · intro x hx y hy hxy
    have hxf := realAxisMultiEdgeSideIndices_face_mem m hx
    have hyf := realAxisMultiEdgeSideIndices_face_mem m hy
    obtain ⟨hface, hside⟩ :=
      realAxisFaceSideEdge_injective m hxf hyf hxy
    exact Prod.ext hface hside

private theorem realAxisMultiEdgeSideIndices_length_aux
    (fs : List Face) :
    (fs.flatMap fun f : Face => [(f, 0), (f, 1), (f, 2)]).length =
      3 * fs.length := by
  induction fs with
  | nil =>
      simp
  | cons f fs ih =>
      simp [ih]
      omega


private theorem matrix_list_sum_map_mul_left
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (xs.map fun X => A * X).sum = A * xs.sum := by
  induction xs with
  | nil =>
      simp
  | cons X xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem trace_list_map_square_orthogonal
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List α)
    (F : α → Matrix ι ι ℂ)
    (hxs : xs.Nodup)
    (horth : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      Matrix.trace (F a * F b) = 0) :
    Matrix.trace ((xs.map F).sum * (xs.map F).sum) =
      (xs.map fun a => Matrix.trace (F a * F a)).sum := by
  induction xs with
  | nil =>
      simp
  | cons a xs ih =>
      have hparts := List.nodup_cons.mp hxs
      have horthTail :
          ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
            Matrix.trace (F x * F y) = 0 := by
        intro x hx y hy hxy
        exact horth x (by simp [hx]) y (by simp [hy]) hxy
      have hcrossLeft :
          Matrix.trace (F a * (xs.map F).sum) = 0 := by
        rw [← matrix_list_sum_map_mul_left (xs.map F) (F a)]
        rw [trace_sum_list]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hz
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hN
        have hne : a ≠ b := by
          intro hab
          apply hparts.1
          simpa [hab] using hb
        exact horth a (by simp) b (by simp [hb]) hne

      have hcrossRight :
          Matrix.trace ((xs.map F).sum * F a) = 0 := by
        calc
          Matrix.trace ((xs.map F).sum * F a) =
              Matrix.trace (F a * (xs.map F).sum) :=
            Matrix.trace_mul_comm _ _
          _ = 0 := hcrossLeft
      have hexpand :
          (F a + (xs.map F).sum) *
              (F a + (xs.map F).sum) =
            F a * F a + F a * (xs.map F).sum +
              (xs.map F).sum * F a +
              (xs.map F).sum * (xs.map F).sum := by
        noncomm_ring
      calc
        Matrix.trace
            (((a :: xs).map F).sum * ((a :: xs).map F).sum) =
            Matrix.trace
              ((F a + (xs.map F).sum) *
                (F a + (xs.map F).sum)) := by
          simp only [List.map_cons, List.sum_cons]
        _ = Matrix.trace (F a * F a) +
              Matrix.trace ((xs.map F).sum * (xs.map F).sum) := by
          rw [hexpand]
          simp only [Matrix.trace_add]
          rw [hcrossLeft, hcrossRight]
          ring
        _ = ((a :: xs).map fun x =>
              Matrix.trace (F x * F x)).sum := by
          simp only [List.map_cons, List.sum_cons]
          rw [ih hparts.2 horthTail]

theorem realAxisMultiEdgeAdjacency_trace_sq_closed_form
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
       realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) =
      (12 * (3 : ℂ) ^ m) := by
  classical
  let xs := realAxisMultiEdgeSideIndices m
  let F := realAxisMultiEdgeSideBlockAt m angleOfSide axisOfFaceSide
  have hblocks :
      xs.map F =
        realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide := by
    simp [xs, F, realAxisMultiEdgeSideIndices,
      realAxisMultiEdgeSideBlocks, realAxisMultiEdgeSideBlockAt,
      List.map_flatMap]
  have hnodup : xs.Nodup := by
    exact realAxisMultiEdgeSideIndices_nodup m
  have horth :
      ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
        Matrix.trace (F x * F y) = 0 := by
    intro x hx y hy hxy
    exact realAxisFaceSideBlock_cross_trace
      m angleOfSide axisOfFaceSide x.1 y.1
      (realAxisMultiEdgeSideIndices_face_mem m hx)
      (realAxisMultiEdgeSideIndices_face_mem m hy)
      x.2 y.2
      (by
        intro h
        exact hxy (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
  have hself :
      ∀ x ∈ xs, Matrix.trace (F x * F x) = 4 := by
    intro x hx
    exact realAxisFaceSideBlock_trace_sq
      m angleOfSide axisOfFaceSide x.1
      (realAxisMultiEdgeSideIndices_face_mem m hx) x.2
  have hsum :
      ∀ l : List (Face × Fin 3),
        (∀ x ∈ l, Matrix.trace (F x * F x) = 4) →
        (l.map fun x => Matrix.trace (F x * F x)).sum =
          (4 : ℂ) * (l.length : ℂ) := by
    intro l
    induction l with
    | nil =>
        intro hl
        simp
    | cons x l ih =>
        intro hl
        have hx := hl x (by simp)
        have htail : ∀ y ∈ l, Matrix.trace (F y * F y) = 4 := by
          intro y hy
          exact hl y (by simp [hy])
        simp only [List.map_cons, List.sum_cons,
          List.length_cons, hx]
        rw [ih htail]
        push_cast
        ring
  have hlength :
      xs.length = 3 ^ (m + 1) := by
    calc
      xs.length =
          3 * (facesExact m).length := by
        simpa [xs, realAxisMultiEdgeSideIndices] using
          realAxisMultiEdgeSideIndices_length_aux (facesExact m)
      _ = 3 * 3 ^ m := by rw [facesExact_length]
      _ = 3 ^ (m + 1) := by rw [pow_succ]; ring
  change Matrix.trace
    ((realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).sum *
     (realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).sum) =
      (12 * (3 : ℂ) ^ m)
  rw [← hblocks]
  rw [trace_list_map_square_orthogonal xs F hnodup horth]
  rw [hsum xs hself]
  have hlengthC : (xs.length : ℂ) = (3 : ℂ) ^ (m + 1) := by
    exact_mod_cast hlength
  rw [hlengthC, pow_succ]
  ring

theorem realAxisMultiEdgeOperator_trace_two_closed_form
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 2) =
      60 * (3 : ℂ) ^ m - 24 := by
  rw [realAxisMultiEdgeOperator_trace_two_split,
    realAxisMultiEdgeDiagonal_trace_sq_closed_form,
    realAxisMultiEdgeAdjacency_trace_sq_closed_form]
  ring


theorem realAxisMultiEdgeOperator_trace_two_succ
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeOperator (m + 1) angleOfSide axisOfFaceSide ^ 2) =
      3 * Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 2) + 48 := by
  rw [realAxisMultiEdgeOperator_trace_two_closed_form
      (m + 1) angleOfSide axisOfFaceSide,
    realAxisMultiEdgeOperator_trace_two_closed_form
      m angleOfSide axisOfFaceSide]
  rw [pow_succ]
  ring

private theorem realAxisMultiEdge_trace_cube_split_noncomm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D A : Matrix ι ι ℂ) :
    Matrix.trace ((D + A) ^ 3) =
      Matrix.trace (D * D * D) +
        3 * Matrix.trace (D * D * A) +
        3 * Matrix.trace (D * A * A) +
        Matrix.trace (A * A * A) := by
  have hexpand :
      (D + A) ^ 3 =
        D * D * D + D * D * A + D * A * D + D * A * A +
        A * D * D + A * D * A + A * A * D + A * A * A := by
    noncomm_ring
  have hDAD :
      Matrix.trace (D * A * D) =
        Matrix.trace (D * D * A) := by
    simpa [Matrix.mul_assoc] using
      (trace_cyclic_list (n := ι) [D, A] [D])
  have hADD :
      Matrix.trace (A * D * D) =
        Matrix.trace (D * D * A) := by
    simpa [Matrix.mul_assoc] using
      (trace_cyclic_list (n := ι) [A] [D, D])
  have hADA :
      Matrix.trace (A * D * A) =
        Matrix.trace (D * A * A) := by
    simpa [Matrix.mul_assoc] using
      (trace_cyclic_list (n := ι) [A] [D, A])
  have hAAD :
      Matrix.trace (A * A * D) =
        Matrix.trace (D * A * A) := by
    simpa [Matrix.mul_assoc] using
      (trace_cyclic_list (n := ι) [A, A] [D])
  calc
    Matrix.trace ((D + A) ^ 3) =
        Matrix.trace
          (D * D * D + D * D * A + D * A * D + D * A * A +
           A * D * D + A * D * A + A * A * D + A * A * A) := by
      rw [hexpand]
    _ = Matrix.trace (D * D * D) +
          3 * Matrix.trace (D * D * A) +
          3 * Matrix.trace (D * A * A) +
          Matrix.trace (A * A * A) := by
      simp only [Matrix.trace_add]
      rw [hDAD, hADD, hADA, hAAD]
      ring

theorem realAxisMultiEdgeDiagonal_sq_mul_adjacency_trace_zero
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisMultiEdgeDiagonal m *
       realAxisMultiEdgeDiagonal m *
       realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) = 0 := by
  classical
  simp [Matrix.trace, Matrix.mul_apply,
    realAxisMultiEdgeDiagonal,
    realAxisMultiEdgeAdjacency_diagonal]

theorem realAxisMultiEdgeOperator_trace_three_split
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 3) =
      Matrix.trace (realAxisMultiEdgeDiagonal m *
        realAxisMultiEdgeDiagonal m *
        realAxisMultiEdgeDiagonal m) +
      3 * Matrix.trace
        (realAxisMultiEdgeDiagonal m *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) +
      Matrix.trace
        (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) := by
  let D := realAxisMultiEdgeDiagonal m
  let A := realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide
  have hsplit := realAxisMultiEdge_trace_cube_split_noncomm D A
  have hzero : Matrix.trace (D * D * A) = 0 := by
    dsimp [D, A]
    exact realAxisMultiEdgeDiagonal_sq_mul_adjacency_trace_zero
      m angleOfSide axisOfFaceSide
  have hop :
      realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide = D + A := rfl
  calc
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 3) =
        Matrix.trace ((D + A) ^ 3) := by
      rw [hop]
    _ = Matrix.trace (D * D * D) +
          3 * Matrix.trace (D * A * A) +
          Matrix.trace (A * A * A) := by
      rw [hsplit, hzero]
      ring



private def cubeCopyA (m : ℕ) (q : Point) : ℕ :=
  if q ∈ (vertexOrder m).toFinset then pdeg m q else 0

private def cubeCopyB (m : ℕ) (q : Point) : ℕ :=
  if 2 ^ m ≤ q.1 ∧
      (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset then
    pdeg m (q.1 - 2 ^ m, q.2) else 0

private def cubeCopyC (m : ℕ) (q : Point) : ℕ :=
  if 2 ^ m ≤ q.2 ∧
      (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset then
    pdeg m (q.1, q.2 - 2 ^ m) else 0

private theorem cube_pdeg_O (m : ℕ) :
    pdeg m (0, 0) = 2 := by
  rw [pdeg_eq_two_mul_faceIncidenceCount m (0, 0) (corner00_mem m),
    realAxisFaceIncidenceCount_corner_O]

private theorem cube_pdeg_X (m : ℕ) :
    pdeg m (2 ^ m, 0) = 2 := by
  rw [pdeg_eq_two_mul_faceIncidenceCount m
      (2 ^ m, 0) (cornerX_mem m),
    realAxisFaceIncidenceCount_corner_X]

private theorem cube_pdeg_Y (m : ℕ) :
    pdeg m (0, 2 ^ m) = 2 := by
  rw [pdeg_eq_two_mul_faceIncidenceCount m
      (0, 2 ^ m) (cornerY_mem m),
    realAxisFaceIncidenceCount_corner_Y]

private theorem cube_copy_sum_A (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (cubeCopyA m q) ^ 3) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
  rw [sum_succ_A]
  · apply Finset.sum_congr rfl
    intro q hq
    simp [cubeCopyA, hq]
  · intro q hq hnot
    simp [cubeCopyA, hnot]

private theorem cube_copy_sum_B (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (cubeCopyB m q) ^ 3) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
  rw [sum_succ_B]
  · apply Finset.sum_congr rfl
    intro q hq
    simp only [shiftPoint]
    have hle : 2 ^ m ≤ q.1 + 2 ^ m := by omega
    have hsub : q.1 + 2 ^ m - 2 ^ m = q.1 := by omega
    simp [cubeCopyB, hle, hsub, hq]
  · intro q hq hnot
    by_cases hle : 2 ^ m ≤ q.1
    · by_cases hmem :
          (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
      · exfalso
        apply hnot
        rw [Finset.mem_image]
        refine ⟨(q.1 - 2 ^ m, q.2), hmem, ?_⟩
        simp only [shiftPoint]
        ext <;> simp; omega
      · simp [cubeCopyB, hle, hmem]
    · simp [cubeCopyB, hle]

private theorem cube_copy_sum_C (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (cubeCopyC m q) ^ 3) =
    ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
  rw [sum_succ_C]
  · apply Finset.sum_congr rfl
    intro q hq
    simp only [shiftPoint]
    have hle : 2 ^ m ≤ q.2 + 2 ^ m := by omega
    have hsub : q.2 + 2 ^ m - 2 ^ m = q.2 := by omega
    simp [cubeCopyC, hle, hsub, hq]
  · intro q hq hnot
    by_cases hle : 2 ^ m ≤ q.2
    · by_cases hmem :
          (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
      · exfalso
        apply hnot
        rw [Finset.mem_image]
        refine ⟨(q.1, q.2 - 2 ^ m), hmem, ?_⟩
        simp only [shiftPoint]
        ext <;> simp; omega
      · simp [cubeCopyC, hle, hmem]
    · simp [cubeCopyC, hle]

private theorem cube_AB_support (m : ℕ) (q : Point)
    (hq : q ≠ (2 ^ m, 0)) :
    cubeCopyA m q = 0 ∨ cubeCopyB m q = 0 := by
  by_cases ha : q ∈ (vertexOrder m).toFinset
  · by_cases hle : 2 ^ m ≤ q.1
    · by_cases hb :
          (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
      · have hbound : q.1 + q.2 ≤ 2 ^ m := by
          simpa using
            vertexOrder_sum_le m q (List.mem_toFinset.mp ha)
        have hcoord : q = (2 ^ m, 0) := by
          rcases q with ⟨x, y⟩
          apply Prod.ext <;> omega
        exact (hq hcoord).elim
      · right
        simp [cubeCopyB, hle, hb]
    · right
      simp [cubeCopyB, hle]
  · left
    simp [cubeCopyA, ha]

private theorem cube_AC_support (m : ℕ) (q : Point)
    (hq : q ≠ (0, 2 ^ m)) :
    cubeCopyA m q = 0 ∨ cubeCopyC m q = 0 := by
  by_cases ha : q ∈ (vertexOrder m).toFinset
  · by_cases hle : 2 ^ m ≤ q.2
    · by_cases hc :
          (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
      · have hbound : q.1 + q.2 ≤ 2 ^ m := by
          simpa using
            vertexOrder_sum_le m q (List.mem_toFinset.mp ha)
        have hcoord : q = (0, 2 ^ m) := by
          rcases q with ⟨x, y⟩
          apply Prod.ext <;> omega
        exact (hq hcoord).elim
      · right
        simp [cubeCopyC, hle, hc]
    · right
      simp [cubeCopyC, hle]
  · left
    simp [cubeCopyA, ha]

private theorem cube_BC_support (m : ℕ) (q : Point)
    (hq : q ≠ (2 ^ m, 2 ^ m)) :
    cubeCopyB m q = 0 ∨ cubeCopyC m q = 0 := by
  by_cases hleB : 2 ^ m ≤ q.1
  · by_cases hmemB :
        (q.1 - 2 ^ m, q.2) ∈ (vertexOrder m).toFinset
    · by_cases hleC : 2 ^ m ≤ q.2
      · by_cases hmemC :
            (q.1, q.2 - 2 ^ m) ∈ (vertexOrder m).toFinset
        · have hbound : q.1 - 2 ^ m + q.2 ≤ 2 ^ m := by
            simpa using
              vertexOrder_sum_le m (q.1 - 2 ^ m, q.2)
                (List.mem_toFinset.mp hmemB)
          have hcoord : q = (2 ^ m, 2 ^ m) := by
            rcases q with ⟨x, y⟩
            apply Prod.ext <;> omega
          exact (hq hcoord).elim
        · right
          simp [cubeCopyC, hleC, hmemC]
      · right
        simp [cubeCopyC, hleC]
    · left
      simp [cubeCopyB, hleB, hmemB]
  · left
    simp [cubeCopyB, hleB]

private theorem cube_copy_pair_sum
    (S : Finset Point) (f g : Point → ℕ) (corner : Point)
    (hcorner : corner ∈ S)
    (hf : f corner = 2) (hg : g corner = 2)
    (hsupport : ∀ q, q ≠ corner → f q = 0 ∨ g q = 0)
    (r t : ℕ) (hr : r ≠ 0) (ht : t ≠ 0) :
    (∑ q ∈ S, (f q) ^ r * (g q) ^ t) = 2 ^ (r + t) := by
  classical
  rw [Finset.sum_eq_single corner]
  · rw [hf, hg]
    exact (Nat.pow_add 2 r t).symm
  · intro q hq hne
    rcases hsupport q (by
      intro h
      exact hne h) with hzero | hzero
    · simp [hzero, hr]
    · simp [hzero, ht]
  · intro hnot
    exact (hnot hcorner).elim

private theorem cube_ABC_point (m : ℕ) (q : Point) :
    cubeCopyA m q * cubeCopyB m q * cubeCopyC m q = 0 := by
  let s : ℕ := 2 ^ m
  by_cases hcorner : q = (s, 0)
  · subst q
    have hs : 0 < s := by
      dsimp [s]
      exact Nat.two_pow_pos m
    have hfalse : ¬ s ≤ (0 : ℕ) := by omega
    simp [cubeCopyC, s, hfalse]
  · rcases cube_AB_support m q (by simpa [s] using hcorner) with hA | hB
    · simp [hA]
    · simp [hB]

theorem pdeg_cube_sum_succ (m : ℕ) :
    (∑ q ∈ (vertexOrder (m + 1)).toFinset,
      (pdeg (m + 1) q) ^ 3) =
    3 * (∑ q ∈ (vertexOrder m).toFinset,
      (pdeg m q) ^ 3) + 144 := by
  classical
  let S := (vertexOrder (m + 1)).toFinset
  let A := cubeCopyA m
  let B := cubeCopyB m
  let C := cubeCopyC m
  let s : ℕ := 2 ^ m
  have hdecomp (q : Point) :
      pdeg (m + 1) q = A q + B q + C q := by
    simpa [A, B, C, cubeCopyA, cubeCopyB, cubeCopyC] using
      pdeg_succ m q
  have hAcorner : (s, 0) ∈ S := by
    apply V_subset_succ
    exact List.mem_toFinset.mpr (by simpa [s] using cornerX_mem m)
  have hA_X : A (s, 0) = 2 := by
    simp [A, cubeCopyA, s, cube_pdeg_X, cornerX_mem]
  have hB_O : B (s, 0) = 2 := by
    simp [B, cubeCopyB, s, cube_pdeg_O, corner00_mem]
  have hABsupport :
      ∀ q, q ≠ (s, 0) → A q = 0 ∨ B q = 0 := by
    intro q hq
    exact cube_AB_support m q (by simpa [s] using hq)
  have hAB1 :
      (∑ q ∈ S, (A q) ^ 2 * B q) = 8 := by
    simpa [S, A, B] using
      (cube_copy_pair_sum S A B (s, 0) hAcorner hA_X hB_O
        hABsupport 2 1 (by decide) (by decide))
  have hAB2 :
      (∑ q ∈ S, A q * (B q) ^ 2) = 8 := by
    simpa [S, A, B] using
      (cube_copy_pair_sum S A B (s, 0) hAcorner hA_X hB_O
        hABsupport 1 2 (by decide) (by decide))

  have hACcorner : (0, s) ∈ S := by
    apply V_subset_succ
    exact List.mem_toFinset.mpr (by simpa [s] using cornerY_mem m)
  have hA_Y : A (0, s) = 2 := by
    simp [A, cubeCopyA, s, cube_pdeg_Y, cornerY_mem]
  have hC_O : C (0, s) = 2 := by
    simp [C, cubeCopyC, s, cube_pdeg_O, corner00_mem]
  have hACsupport :
      ∀ q, q ≠ (0, s) → A q = 0 ∨ C q = 0 := by
    intro q hq
    exact cube_AC_support m q (by simpa [s] using hq)
  have hAC1 :
      (∑ q ∈ S, (A q) ^ 2 * C q) = 8 := by
    simpa [S, A, C] using
      (cube_copy_pair_sum S A C (0, s) hACcorner hA_Y hC_O
        hACsupport 2 1 (by decide) (by decide))
  have hAC2 :
      (∑ q ∈ S, A q * (C q) ^ 2) = 8 := by
    simpa [S, A, C] using
      (cube_copy_pair_sum S A C (0, s) hACcorner hA_Y hC_O
        hACsupport 1 2 (by decide) (by decide))

  have hBCcorner : (s, s) ∈ S := by
    apply List.mem_toFinset.mpr
    rw [mem_vertexOrder_succ_iff]
    exact Or.inr (Or.inl
      (List.mem_map.mpr
        ⟨(0, s), by simpa [s] using cornerY_mem m,
          by simp [shiftPoint, s]⟩))
  have hB_Y : B (s, s) = 2 := by
    simp [B, cubeCopyB, s, cube_pdeg_Y, cornerY_mem]
  have hC_X : C (s, s) = 2 := by
    simp [C, cubeCopyC, s, cube_pdeg_X, cornerX_mem]
  have hBCsupport :
      ∀ q, q ≠ (s, s) → B q = 0 ∨ C q = 0 := by
    intro q hq
    exact cube_BC_support m q (by simpa [s] using hq)
  have hBC1 :
      (∑ q ∈ S, (B q) ^ 2 * C q) = 8 := by
    simpa [S, B, C] using
      (cube_copy_pair_sum S B C (s, s) hBCcorner hB_Y hC_X
        hBCsupport 2 1 (by decide) (by decide))
  have hBC2 :
      (∑ q ∈ S, B q * (C q) ^ 2) = 8 := by
    simpa [S, B, C] using
      (cube_copy_pair_sum S B C (s, s) hBCcorner hB_Y hC_X
        hBCsupport 1 2 (by decide) (by decide))

  have hABC :
      (∑ q ∈ S, A q * B q * C q) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    exact cube_ABC_point m q

  have hExpand :
      (∑ q ∈ S, (A q + B q + C q) ^ 3) =
        (∑ q ∈ S, (A q) ^ 3) +
        (∑ q ∈ S, (B q) ^ 3) +
        (∑ q ∈ S, (C q) ^ 3) +
        3 * ((∑ q ∈ S, (A q) ^ 2 * B q) +
          (∑ q ∈ S, A q * (B q) ^ 2) +
          (∑ q ∈ S, (A q) ^ 2 * C q) +
          (∑ q ∈ S, A q * (C q) ^ 2) +
          (∑ q ∈ S, (B q) ^ 2 * C q) +
          (∑ q ∈ S, B q * (C q) ^ 2)) +
        6 * (∑ q ∈ S, A q * B q * C q) := by
    calc
      _ = ∑ q ∈ S,
          ((A q) ^ 3 + (B q) ^ 3 + (C q) ^ 3 +
            3 * ((A q) ^ 2 * B q + A q * (B q) ^ 2 +
              (A q) ^ 2 * C q + A q * (C q) ^ 2 +
              (B q) ^ 2 * C q + B q * (C q) ^ 2) +
            6 * (A q * B q * C q)) := by
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

  have hsumA :
      (∑ q ∈ S, (A q) ^ 3) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
    simpa [S, A] using cube_copy_sum_A m
  have hsumB :
      (∑ q ∈ S, (B q) ^ 3) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
    simpa [S, B] using cube_copy_sum_B m
  have hsumC :
      (∑ q ∈ S, (C q) ^ 3) =
        ∑ q ∈ (vertexOrder m).toFinset, (pdeg m q) ^ 3 := by
    simpa [S, C] using cube_copy_sum_C m

  calc
    _ = ∑ q ∈ S, (A q + B q + C q) ^ 3 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hdecomp q]
    _ = (∑ q ∈ S, (A q) ^ 3) +
        (∑ q ∈ S, (B q) ^ 3) +
        (∑ q ∈ S, (C q) ^ 3) +
        3 * ((∑ q ∈ S, (A q) ^ 2 * B q) +
          (∑ q ∈ S, A q * (B q) ^ 2) +
          (∑ q ∈ S, (A q) ^ 2 * C q) +
          (∑ q ∈ S, A q * (C q) ^ 2) +
          (∑ q ∈ S, (B q) ^ 2 * C q) +
          (∑ q ∈ S, B q * (C q) ^ 2)) +
        6 * (∑ q ∈ S, A q * B q * C q) := hExpand
    _ = 3 * (∑ q ∈ (vertexOrder m).toFinset,
          (pdeg m q) ^ 3) + 144 := by
      rw [hsumA, hsumB, hsumC,
        hAB1, hAB2, hAC1, hAC2, hBC1, hBC2, hABC]
      ring

theorem pdeg_cube_sum_closed_form (m : ℕ) :
    (∑ q ∈ (vertexOrder m).toFinset,
      (pdeg m q) ^ 3) = 96 * 3 ^ m - 72 := by
  induction m with
  | zero =>
      decide
  | succ m ih =>
      rw [pdeg_cube_sum_succ, ih, pow_succ]
      have hpow : 0 < 3 ^ m :=
        pow_pos (by decide : 0 < (3 : ℕ)) m
      omega


theorem realAxisMultiEdgeDiagonal_trace_cube_closed_form (m : ℕ) :
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeDiagonal m) =
      (192 * (3 : ℂ) ^ m - 144) := by
  classical
  have htrace :
      Matrix.trace
          (realAxisMultiEdgeDiagonal m *
            realAxisMultiEdgeDiagonal m *
            realAxisMultiEdgeDiagonal m) =
        ∑ u : HilbertIndex m,
          (Complex.ofReal
            (realAxisMultiEdgeDegree m (realAxisHilbertPoint u))) ^ 3 := by
    simp [Matrix.trace, Matrix.mul_apply,
      realAxisMultiEdgeDiagonal, pow_succ]
  have hsum :
      (∑ v : Vertex m,
        realAxisMultiEdgeDegree m (vpt v) ^ 3) =
      96 * 3 ^ m - 72 := by
    calc
      _ = ∑ v : Vertex m, (pdeg m (vpt v)) ^ 3 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [realAxisMultiEdgeDegree_eq_pdeg m (vpt v) (vpt_mem v)]
      _ = ∑ p ∈ (vertexOrder m).toFinset, (pdeg m p) ^ 3 :=
        sum_vertex_eq_sum_points (fun p : Point => (pdeg m p) ^ 3)
      _ = 96 * 3 ^ m - 72 :=
        pdeg_cube_sum_closed_form m
  have hsumC :
      (∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 3)) =
      (96 * (3 : ℂ) ^ m - 72) := by
    calc
      _ = (∑ v : Vertex m,
          (realAxisMultiEdgeDegree m (vpt v) ^ 3 : ℂ)) := by
        simp
      _ = ((∑ v : Vertex m,
          realAxisMultiEdgeDegree m (vpt v) ^ 3 : ℕ) : ℂ) := by
        simp
      _ = ((96 * 3 ^ m - 72 : ℕ) : ℂ) := by
        rw [hsum]
      _ = 96 * (3 : ℂ) ^ m - 72 := by
        have hp : 0 < 3 ^ m :=
          pow_pos (by decide : 0 < (3 : ℕ)) m
        have h72 : 72 ≤ 96 * 3 ^ m := by omega
        rw [Nat.cast_sub h72]
        push_cast
        ring
  rw [htrace]
  simp only [HilbertIndex, Fintype.sum_prod_type]
  have hpoint (v : Vertex m) (s : C2) :
      realAxisHilbertPoint (v, s) = vpt v := rfl
  simp_rw [hpoint]
  simp only [Fin.sum_univ_two]
  simp only [← two_mul]
  rw [← Finset.mul_sum]
  have hsumPow :
      (∑ v : Vertex m,
        (Complex.ofReal
          (realAxisMultiEdgeDegree m (vpt v))) ^ 3) =
      96 * (3 : ℂ) ^ m - 72 := by
    calc
      _ = ∑ v : Vertex m,
          Complex.ofReal
            (realAxisMultiEdgeDegree m (vpt v) ^ 3) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Complex.ofReal_pow]
      _ = 96 * (3 : ℂ) ^ m - 72 := hsumC
  rw [hsumPow]
  ring
private theorem realAxisMultiEdgeDiagonal_trace_mul_spinBlock
    (m : ℕ) (Q : Matrix (HilbertIndex m) (HilbertIndex m) ℂ) :
    Matrix.trace (realAxisMultiEdgeDiagonal m * Q) =
      ∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
          Matrix.trace (spinBlock Q v v) := by
  classical
  letI : Finite (Vertex m) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype (Vertex m) := Fintype.ofFinite (Vertex m)
  letI : Finite (HilbertIndex m) := inferInstance
  letI : Fintype (HilbertIndex m) :=
    Fintype.ofFinite (HilbertIndex m)
  have hpoint (v : Vertex m) (s : C2) :
      realAxisHilbertPoint (v, s) = vpt v := rfl
  simp [Matrix.trace, Matrix.mul_apply,
    realAxisMultiEdgeDiagonal, HilbertIndex,
    Fintype.sum_prod_type, spinBlock, Fin.sum_univ_two, hpoint]
  apply Finset.sum_congr rfl
  intro v hv
  ring



private theorem matrix_list_sum_map_mul_right_local
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (xs.map fun X => X * A).sum = xs.sum * A := by
  induction xs with
  | nil =>
      simp
  | cons X xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem trace_left_mul_list_sum_square_orthogonal
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ)
    (xs : List α)
    (F : α → Matrix ι ι ℂ)
    (hxs : xs.Nodup)
    (horth : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      Matrix.trace (D * F a * F b) = 0) :
    Matrix.trace
        (D * ((xs.map F).sum * (xs.map F).sum)) =
      (xs.map fun a => Matrix.trace (D * F a * F a)).sum := by
  induction xs with
  | nil =>
      simp
  | cons a xs ih =>
      have hparts := List.nodup_cons.mp hxs
      have horthTail :
          ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
            Matrix.trace (D * F x * F y) = 0 := by
        intro x hx y hy hxy
        exact horth x (by simp [hx]) y (by simp [hy]) hxy
      have hcrossLeft :
          Matrix.trace (D * F a * (xs.map F).sum) = 0 := by
        rw [← matrix_list_sum_map_mul_left (xs.map F) (D * F a)]
        rw [trace_sum_list]
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hz
        obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hM
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hN
        have hne : a ≠ b := by
          intro hab
          apply hparts.1
          simpa [hab] using hb
        exact horth a (by simp) b (by simp [hb]) hne
      have hcrossRight :
          Matrix.trace (D * (xs.map F).sum * F a) = 0 := by
        calc
          _ = Matrix.trace (D * ((xs.map F).sum * F a)) := by
            rw [Matrix.mul_assoc]
          _ = Matrix.trace
              (D * ((xs.map F).map (fun X => X * F a)).sum) := by
            rw [← matrix_list_sum_map_mul_right_local (xs.map F) (F a)]
          _ = Matrix.trace
              ((((xs.map F).map (fun X => X * F a)).map
                (fun X => D * X)).sum) := by
            rw [← matrix_list_sum_map_mul_left
              ((xs.map F).map (fun X => X * F a)) D]
          _ = Matrix.trace
              ((xs.map fun b => D * (F b * F a)).sum) := by
            simp only [List.map_map, Function.comp_def]
          _ = 0 := by
            rw [trace_sum_list]
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hz
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hM
            have hne : b ≠ a := by
              intro hba
              apply hparts.1
              simpa [hba] using hb
            simpa [Matrix.mul_assoc] using
              horth b (by simp [hb]) a (by simp) hne
      have hexpand :
          D * ((F a + (xs.map F).sum) *
            (F a + (xs.map F).sum)) =
          D * F a * F a +
            D * F a * (xs.map F).sum +
            D * (xs.map F).sum * F a +
            D * (xs.map F).sum * (xs.map F).sum := by
        noncomm_ring
      calc
        Matrix.trace
            (D * (((a :: xs).map F).sum *
              ((a :: xs).map F).sum)) =
            Matrix.trace
              (D * ((F a + (xs.map F).sum) *
                (F a + (xs.map F).sum))) := by
          simp only [List.map_cons, List.sum_cons]
        _ = Matrix.trace (D * F a * F a) +
              Matrix.trace
                (D * ((xs.map F).sum * (xs.map F).sum)) := by
          rw [hexpand]
          simp only [Matrix.trace_add]
          rw [hcrossLeft, hcrossRight]
          simp only [Matrix.mul_assoc]
          ring
        _ = ((a :: xs).map fun x =>
              Matrix.trace (D * F x * F x)).sum := by
          simp only [List.map_cons, List.sum_cons]
          rw [ih hparts.2 horthTail]


private theorem sum_weighted_two_point_indicator
    {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (a b : α)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (∑ x ∈ s, f x * (if x = a ∨ x = b then 1 else 0)) =
      f a + f b := by
  classical
  have hsplit (x : α) :
      f x * (if x = a ∨ x = b then 1 else 0) =
        (if x = a then f x else 0) +
        (if x = b then f x else 0) := by
    by_cases hxa : x = a
    · simp [hxa, hab]
    · by_cases hxb : x = b
      · simp [hxb, hxa, hab.symm]
      · simp [hxa, hxb]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hsumA :
      (∑ x ∈ s, if x = a then f x else 0) = f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x hx hxa
      simp [hxa]
    · intro hna
      exact (hna ha).elim
  have hsumB :
      (∑ x ∈ s, if x = b then f x else 0) = f b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro x hx hxb
      simp [hxb]
    · intro hnb
      exact (hnb hb).elim
  rw [hsumA, hsumB]


private theorem realAxisMultiEdgeDegree_sq_sum_eq_edge_endpoint_sum
    (m : ℕ) :
    (∑ v : Vertex m,
      realAxisMultiEdgeDegree m (vpt v) ^ 2) =
    ((realAxisAllFaceSideEdges m).toFinset).sum
      (fun e : Point × Point =>
        realAxisMultiEdgeDegree m e.1 +
          realAxisMultiEdgeDegree m e.2) := by
  classical
  let E : Finset (Point × Point) :=
    (realAxisAllFaceSideEdges m).toFinset
  let V := (vertexOrder m).toFinset
  change
    (∑ v : Vertex m,
      realAxisMultiEdgeDegree m (vpt v) ^ 2) =
    E.sum (fun e : Point × Point =>
      realAxisMultiEdgeDegree m e.1 +
        realAxisMultiEdgeDegree m e.2)
  have hswap :
      (∑ p ∈ V,
        E.sum (fun e : Point × Point =>
          realAxisMultiEdgeDegree m p *
            (if e.1 = p ∨ e.2 = p then 1 else 0))) =
      E.sum (fun e : Point × Point =>
        ∑ p ∈ V,
          realAxisMultiEdgeDegree m p *
            (if e.1 = p ∨ e.2 = p then 1 else 0)) := by
    rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ V, realAxisMultiEdgeDegree m p ^ 2 :=
      sum_vertex_eq_sum_points (m := m)
        (f := fun p : Point => realAxisMultiEdgeDegree m p ^ 2)
    _ = ∑ p ∈ V,
          realAxisMultiEdgeDegree m p *
            (E.sum (fun e : Point × Point =>
              if e.1 = p ∨ e.2 = p then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hdegree :=
        realAxisMultiEdgeDegree_as_finset_sum m p
      calc
        realAxisMultiEdgeDegree m p ^ 2 =
            realAxisMultiEdgeDegree m p *
              realAxisMultiEdgeDegree m p := by ring
        _ = realAxisMultiEdgeDegree m p *
              (E.sum (fun e : Point × Point =>
                if e.1 = p ∨ e.2 = p then 1 else 0)) := by
          congr 1
    _ = ∑ p ∈ V,
          E.sum (fun e : Point × Point =>
            realAxisMultiEdgeDegree m p *
              (if e.1 = p ∨ e.2 = p then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
    _ = E.sum (fun e : Point × Point =>
          ∑ p ∈ V,
            realAxisMultiEdgeDegree m p *
              (if e.1 = p ∨ e.2 = p then 1 else 0)) := hswap
    _ = E.sum (fun e : Point × Point =>
          realAxisMultiEdgeDegree m e.1 +
            realAxisMultiEdgeDegree m e.2) := by
      apply Finset.sum_congr rfl
      intro e he
      have heList : e ∈ realAxisAllFaceSideEdges m := by
        have heFinset : e ∈ (realAxisAllFaceSideEdges m).toFinset := by
          simpa [E] using he
        exact List.mem_toFinset.mp heFinset
      have hAdj := realAxisAllFaceSideEdges_adjacent m e heList
      have hEnds :=
        EdgeB_mem m e.1.1 e.1.2 e.2.1 e.2.2 hAdj
      have ha : e.1 ∈ V := by
        change e.1 ∈ (vertexOrder m).toFinset
        rw [List.mem_toFinset]
        exact (mem_vertexOrder_iff m e.1).mpr hEnds.1
      have hb : e.2 ∈ V := by
        change e.2 ∈ (vertexOrder m).toFinset
        rw [List.mem_toFinset]
        exact (mem_vertexOrder_iff m e.2).mpr hEnds.2
      have hne : e.1 ≠ e.2 := by
        rcases List.mem_flatMap.mp heList with
          ⟨f, hf, hside⟩
        simp [realAxisFaceSideEdges] at hside
        rcases hside with rfl | rfl | rfl
        · exact realAxisFaceSideEdge_ne m f hf 0
        · exact realAxisFaceSideEdge_ne m f hf 1
        · exact realAxisFaceSideEdge_ne m f hf 2
      simpa only [eq_comm] using
        (sum_weighted_two_point_indicator
          V
          (fun q : Point => realAxisMultiEdgeDegree m q)
          e.1 e.2 ha hb hne)


private theorem realAxisFaceSideBlock_weighted_trace_sq
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) (side : Fin 3) :
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side *
          realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side) =
      2 *
        (Complex.ofReal
            (realAxisMultiEdgeDegree m
              (realAxisFaceSideEdge f side).1) +
         Complex.ofReal
            (realAxisMultiEdgeDegree m
              (realAxisFaceSideEdge f side).2)) := by
  classical
  let B := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f side
  obtain ⟨a, b, ha, hb, hab, hdiag⟩ :=
    realAxisFaceSideBlock_square_spinBlock_diagonal
      m angleOfSide axisOfFaceSide f hf side
  have hdiagB (v : Vertex m) :
      spinBlock (B * B) v v =
        if v = a then 1 else if v = b then 1 else 0 := by
    simpa [B] using hdiag v
  have htraceBlock (v : Vertex m) :
      Matrix.trace (spinBlock (B * B) v v) =
        if v = a then 2 else if v = b then 2 else 0 := by
    rw [hdiagB v]
    by_cases hva : v = a
    · simp [hva, Matrix.trace]
    · by_cases hvb : v = b
      · simp [hva, hvb, hab.symm, Matrix.trace]
      · simp [hva, hvb, Matrix.trace]
  have hsplit (v : Vertex m) :
      (if v = a then (2 : ℂ) else if v = b then 2 else 0) =
        (if v = a then 2 else 0) +
        (if v = b then 2 else 0) := by
    by_cases hva : v = a
    · simp [hva, hab]
    · by_cases hvb : v = b
      · simp [hva, hvb, hab.symm]
      · simp [hva, hvb]
  have hsumA :
      (∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
          (if v = a then (2 : ℂ) else 0)) =
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt a)) * 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro v hv hva
      simp [hva]
    · intro hna
      exact (hna (Finset.mem_univ a)).elim
  have hsumB :
      (∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
          (if v = b then (2 : ℂ) else 0)) =
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt b)) * 2 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro v hv hvb
      simp [hvb]
    · intro hnb
      exact (hnb (Finset.mem_univ b)).elim
  calc
    Matrix.trace (realAxisMultiEdgeDiagonal m * B * B) =
        Matrix.trace (realAxisMultiEdgeDiagonal m * (B * B)) := by
      rw [Matrix.mul_assoc]
    _ = ∑ v : Vertex m,
          Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
            Matrix.trace (spinBlock (B * B) v v) :=
      realAxisMultiEdgeDiagonal_trace_mul_spinBlock m _
    _ = ∑ v : Vertex m,
          Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
            ((if v = a then (2 : ℂ) else 0) +
             (if v = b then 2 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [htraceBlock v, hsplit v]
    _ = (∑ v : Vertex m,
          Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
            (if v = a then (2 : ℂ) else 0)) +
        (∑ v : Vertex m,
          Complex.ofReal (realAxisMultiEdgeDegree m (vpt v)) *
            (if v = b then 2 else 0)) := by
      simp_rw [mul_add]
      exact Finset.sum_add_distrib
    _ = 2 *
          (Complex.ofReal (realAxisMultiEdgeDegree m (vpt a)) +
           Complex.ofReal (realAxisMultiEdgeDegree m (vpt b))) := by
      rw [hsumA, hsumB]
      ring
    _ = 2 *
          (Complex.ofReal
              (realAxisMultiEdgeDegree m
                (realAxisFaceSideEdge f side).1) +
           Complex.ofReal
              (realAxisMultiEdgeDegree m
                (realAxisFaceSideEdge f side).2)) := by
      rw [← ha, ← hb]


private theorem list_sum_map_congr
    {α β : Type*} [AddCommMonoid β]
    (xs : List α) (f g : α → β)
    (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil =>
      simp
  | cons a xs ih =>
      have ha := h a (by simp)
      have htail : ∀ x ∈ xs, f x = g x := by
        intro x hx
        exact h x (by simp [hx])
      simp only [List.map_cons, List.sum_cons]
      rw [ha, ih htail]


theorem realAxisMultiEdgeDiagonal_mul_adjacency_sq_trace_eq
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
          realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) =
      Matrix.trace
        (realAxisMultiEdgeDiagonal m * realAxisMultiEdgeDiagonal m) := by
  classical
  let xs := realAxisMultiEdgeSideIndices m
  let F := realAxisMultiEdgeSideBlockAt m angleOfSide axisOfFaceSide
  let G : Point × Point → ℂ := fun e =>
    2 *
      (Complex.ofReal (realAxisMultiEdgeDegree m e.1) +
       Complex.ofReal (realAxisMultiEdgeDegree m e.2))
  let E : Finset (Point × Point) :=
    (realAxisAllFaceSideEdges m).toFinset
  have hblocks :
      xs.map F =
        realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide := by
    simp [xs, F, realAxisMultiEdgeSideIndices,
      realAxisMultiEdgeSideBlocks, realAxisMultiEdgeSideBlockAt,
      List.map_flatMap]
  have hnodup : xs.Nodup :=
    realAxisMultiEdgeSideIndices_nodup m
  have horth :
      ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
        Matrix.trace
          (realAxisMultiEdgeDiagonal m * F x * F y) = 0 := by
    intro x hx y hy hxy
    have hIndex : (x.1, x.2) ≠ (y.1, y.2) := by
      intro h
      apply hxy
      exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hcross (v : Vertex m) :
        spinBlock (F x * F y) v v = 0 := by
      simpa [F, realAxisMultiEdgeSideBlockAt] using
        realAxisFaceSideBlock_cross_spinBlock_diagonal
          m angleOfSide axisOfFaceSide x.1 y.1
          (realAxisMultiEdgeSideIndices_face_mem m hx)
          (realAxisMultiEdgeSideIndices_face_mem m hy)
          x.2 y.2 hIndex v
    calc
      Matrix.trace
          (realAxisMultiEdgeDiagonal m * F x * F y) =
          Matrix.trace
            (realAxisMultiEdgeDiagonal m * (F x * F y)) := by
        rw [Matrix.mul_assoc]
      _ = ∑ v : Vertex m,
            Complex.ofReal
              (realAxisMultiEdgeDegree m (vpt v)) *
              Matrix.trace (spinBlock (F x * F y) v v) :=
        realAxisMultiEdgeDiagonal_trace_mul_spinBlock m _
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp [hcross v]
  have htraceExpand :
      Matrix.trace
          (realAxisMultiEdgeDiagonal m *
            (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
             realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide)) =
        (xs.map fun x =>
          Matrix.trace
            (realAxisMultiEdgeDiagonal m * F x * F x)).sum := by
    change Matrix.trace
      (realAxisMultiEdgeDiagonal m *
        ((realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).sum *
         (realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).sum)) = _
    rw [← hblocks]
    exact trace_left_mul_list_sum_square_orthogonal
      (realAxisMultiEdgeDiagonal m) xs F hnodup horth
  have hself (x : Face × Fin 3) (hx : x ∈ xs) :
      Matrix.trace
          (realAxisMultiEdgeDiagonal m * F x * F x) =
        G (realAxisFaceSideEdge x.1 x.2) := by
    simpa [F, G, realAxisMultiEdgeSideBlockAt] using
      realAxisFaceSideBlock_weighted_trace_sq
        m angleOfSide axisOfFaceSide x.1
        (realAxisMultiEdgeSideIndices_face_mem m hx) x.2
  have hsumEndpoint :
      E.sum (fun e : Point × Point =>
        Complex.ofReal (realAxisMultiEdgeDegree m e.1) +
          Complex.ofReal (realAxisMultiEdgeDegree m e.2)) =
      ∑ v : Vertex m,
        Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2) := by
    calc
      _ = E.sum (fun e : Point × Point =>
            ((realAxisMultiEdgeDegree m e.1 +
              realAxisMultiEdgeDegree m e.2 : ℕ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro e he
        simp
      _ = ((E.sum (fun e : Point × Point =>
            realAxisMultiEdgeDegree m e.1 +
              realAxisMultiEdgeDegree m e.2) : ℕ) : ℂ) := by
        simp
      _ = ((∑ v : Vertex m,
            realAxisMultiEdgeDegree m (vpt v) ^ 2 : ℕ) : ℂ) := by
        exact congrArg (fun n : ℕ => (n : ℂ))
          (realAxisMultiEdgeDegree_sq_sum_eq_edge_endpoint_sum m).symm
      _ = ∑ v : Vertex m,
            Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2) := by
        simp
  have hsumSelf :
      (xs.map fun x =>
        Matrix.trace
          (realAxisMultiEdgeDiagonal m * F x * F x)).sum =
      (2 : ℂ) *
        ∑ v : Vertex m,
          Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2) := by
    calc
      _ = (xs.map fun x =>
            G (realAxisFaceSideEdge x.1 x.2)).sum := by
        apply list_sum_map_congr
        intro x hx
        exact hself x hx
      _ = ((realAxisAllFaceSideEdges m).map G).sum := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg
            (fun l : List (Point × Point) => (l.map G).sum)
            (realAxisMultiEdgeSideIndices_map_edges m)
      _ = E.sum G := by
        change ((realAxisAllFaceSideEdges m).map G).sum =
          (realAxisAllFaceSideEdges m).toFinset.sum G
        rw [← List.sum_toFinset _
          (realAxisAllFaceSideEdges_nodup m)]
      _ = (2 : ℂ) *
            E.sum (fun e : Point × Point =>
              Complex.ofReal (realAxisMultiEdgeDegree m e.1) +
              Complex.ofReal (realAxisMultiEdgeDegree m e.2)) := by
        simp [G, Finset.mul_sum]
      _ = (2 : ℂ) *
            ∑ v : Vertex m,
              Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2) := by
        rw [hsumEndpoint]
  calc
    Matrix.trace
        (realAxisMultiEdgeDiagonal m *
          realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
          realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) =
        Matrix.trace
          (realAxisMultiEdgeDiagonal m *
            (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
             realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide)) := by
      rw [Matrix.mul_assoc]
    _ = (xs.map fun x =>
          Matrix.trace
            (realAxisMultiEdgeDiagonal m * F x * F x)).sum :=
      htraceExpand
    _ = (2 : ℂ) *
          ∑ v : Vertex m,
            Complex.ofReal (realAxisMultiEdgeDegree m (vpt v) ^ 2) :=
      hsumSelf
    _ = Matrix.trace
          (realAxisMultiEdgeDiagonal m * realAxisMultiEdgeDiagonal m) := by
      rw [realAxisMultiEdgeDiagonal_trace_sq]


theorem realAxisMultiEdgeOperator_trace_three_split_closed
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeOperator m angleOfSide axisOfFaceSide ^ 3) =
      Matrix.trace
          (realAxisMultiEdgeDiagonal m *
           realAxisMultiEdgeDiagonal m *
           realAxisMultiEdgeDiagonal m) +
        3 * Matrix.trace
          (realAxisMultiEdgeDiagonal m *
           realAxisMultiEdgeDiagonal m) +
        Matrix.trace
          (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
           realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
           realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) := by
  rw [realAxisMultiEdgeOperator_trace_three_split,
    realAxisMultiEdgeDiagonal_mul_adjacency_sq_trace_eq]


end EvgenyTheorem

namespace EvgenyTheorem

private theorem matrix_list_sum_cube_expand
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : List (Matrix ι ι ℂ)) :
    xs.sum * xs.sum * xs.sum =
      (xs.map fun A =>
        (xs.map fun B =>
          (xs.map fun C => A * B * C).sum).sum).sum := by
  calc
    xs.sum * xs.sum * xs.sum =
        xs.sum * (xs.sum * xs.sum) := by
      rw [Matrix.mul_assoc]
    _ = (xs.map fun A => A * (xs.sum * xs.sum)).sum := by
      rw [← matrix_list_sum_map_mul_right_local xs (xs.sum * xs.sum)]
    _ = (xs.map fun A => (A * xs.sum) * xs.sum).sum := by
      apply list_sum_map_congr
      intro A hA
      rw [Matrix.mul_assoc]
    _ = (xs.map fun A =>
          ((xs.map fun B => A * B).sum) * xs.sum).sum := by
      apply list_sum_map_congr
      intro A hA
      rw [← matrix_list_sum_map_mul_left xs A]
    _ = (xs.map fun A =>
          (xs.map fun B => (A * B) * xs.sum).sum).sum := by
      apply list_sum_map_congr
      intro A hA
      rw [← matrix_list_sum_map_mul_right_local
        (xs.map fun B => A * B) xs.sum]
      simp only [List.map_map, Function.comp_def]
    _ = (xs.map fun A =>
          (xs.map fun B =>
            (xs.map fun C => A * B * C).sum).sum).sum := by
      apply list_sum_map_congr
      intro A hA
      apply list_sum_map_congr
      intro B hB
      rw [← matrix_list_sum_map_mul_left xs (A * B)]

private theorem realAxis_trace_sum_list_map_local
    {α : Type*} {n : Type*} [Fintype n] [DecidableEq n]
    (xs : List α) (f : α → Matrix n n ℂ) :
    Matrix.trace ((xs.map f).sum) =
      (xs.map fun x => Matrix.trace (f x)).sum := by
  calc
    Matrix.trace ((xs.map f).sum) =
        ((xs.map f).map Matrix.trace).sum := by
      exact trace_sum_list (n := n) (xs.map f)
    _ = (xs.map fun x => Matrix.trace (f x)).sum := by
      have hmap :
          (xs.map f).map Matrix.trace =
            xs.map (fun x => Matrix.trace (f x)) := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            simp only [List.map_cons, ih]
      rw [hmap]

set_option maxHeartbeats 1000000 in
/-- Exact ordered triple expansion of the multiedge adjacency trace.
Every ordered choice of three face-side occurrences is retained. -/
theorem realAxisMultiEdgeAdjacency_trace_cube_ordered_expansion
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
        (realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide *
         realAxisMultiEdgeAdjacency m angleOfSide axisOfFaceSide) =
      ((realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).map
        fun B =>
          ((realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).map
            fun C =>
              ((realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide).map
                fun E => Matrix.trace (B * C * E)).sum).sum).sum := by
  classical
  let blocks :=
    realAxisMultiEdgeSideBlocks m angleOfSide axisOfFaceSide
  change Matrix.trace (blocks.sum * blocks.sum * blocks.sum) = _
  rw [matrix_list_sum_cube_expand]
  change Matrix.trace
      ((blocks.map fun B =>
        (blocks.map fun C =>
          (blocks.map fun E => B * C * E).sum).sum).sum) =
    ((blocks.map fun B =>
      (blocks.map fun C =>
        (blocks.map fun E => Matrix.trace (B * C * E)).sum).sum).sum)
  calc
    Matrix.trace
        ((blocks.map fun B =>
          (blocks.map fun C =>
            (blocks.map fun E => B * C * E).sum).sum).sum) =
        (blocks.map fun B =>
          Matrix.trace
            ((blocks.map fun C =>
              (blocks.map fun E => B * C * E).sum).sum)).sum := by
      exact realAxis_trace_sum_list_map_local (n := HilbertIndex m)
        blocks
        (fun B =>
          (blocks.map fun C =>
            (blocks.map fun E => B * C * E).sum).sum)
    _ = (blocks.map fun B =>
          (blocks.map fun C =>
            (blocks.map fun E =>
              Matrix.trace (B * C * E)).sum).sum).sum := by
      apply list_sum_map_congr
      intro B hB
      calc
        Matrix.trace
            ((blocks.map fun C =>
              (blocks.map fun E => B * C * E).sum).sum) =
          (blocks.map fun C =>
            Matrix.trace ((blocks.map fun E => B * C * E).sum)).sum := by
          exact realAxis_trace_sum_list_map_local (n := HilbertIndex m)
            blocks
            (fun C => (blocks.map fun E => B * C * E).sum)
        _ = (blocks.map fun C =>
              (blocks.map fun E =>
                Matrix.trace (B * C * E)).sum).sum := by
          apply list_sum_map_congr
          intro C hC
          exact realAxis_trace_sum_list_map_local (n := HilbertIndex m)
            blocks
            (fun E => B * C * E)


private def realAxisDot3_local (a b : RealAxis3) : ℝ :=
  a.x * b.x + a.y * b.y + a.z * b.z

private def realAxisTriple3_local (a b c : RealAxis3) : ℝ :=
  (a.y * b.z - a.z * b.y) * c.x +
  (a.z * b.x - a.x * b.z) * c.y +
  (a.x * b.y - a.y * b.x) * c.z

theorem realAxisRotation_trace_three_product
    (a b c : RealAxis3) (α β γ : ℝ) :
    Matrix.trace
      (realAxisRotation a α *
       realAxisRotation b β *
       realAxisRotation c γ) =
    (2 : ℂ) * Complex.ofReal (
      Real.cos (α / 2) * Real.cos (β / 2) * Real.cos (γ / 2)
      - Real.cos (γ / 2) * Real.sin (α / 2) * Real.sin (β / 2) *
          realAxisDot3_local a b
      - Real.cos (α / 2) * Real.sin (β / 2) * Real.sin (γ / 2) *
          realAxisDot3_local b c
      - Real.cos (β / 2) * Real.sin (α / 2) * Real.sin (γ / 2) *
          realAxisDot3_local a c
      - Real.sin (α / 2) * Real.sin (β / 2) * Real.sin (γ / 2) *
          realAxisTriple3_local a b c) := by
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc
      (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [hI2]
      _ = 1 := by norm_num
  simp [realAxisRotation, su2Rotation, realAxisPauli,
    realAxisDot3_local, realAxisTriple3_local,
    Matrix.trace, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two]
  ring_nf
  simp [hI2, hI4]
  ring



/-- Three face-side blocks whose directed edges form a cycle compose
around that directed cycle, even when the three occurrences belong to
different elementary faces. -/
theorem realAxisFaceSideBlocks_directed_cycle_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 : (realAxisFaceSideEdge f0 s0).2 =
      (realAxisFaceSideEdge f1 s1).1)
    (h12 : (realAxisFaceSideEdge f1 s1).2 =
      (realAxisFaceSideEdge f2 s2).1)
    (h20 : (realAxisFaceSideEdge f2 s2).2 =
      (realAxisFaceSideEdge f0 s0).1) :
    Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) =
    - Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) := by
  classical
  let B0 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0
  let B1 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1
  let B2 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2
  let U0 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0
  let U1 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1
  let U2 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2

  obtain ⟨a, b, ha, hb, hab, hB0⟩ :=
    realAxisFaceSideBlock_spinBlock
      m angleOfSide axisOfFaceSide f0 hf0 s0
  obtain ⟨b', c, hb', hc, hbc, hB1⟩ :=
    realAxisFaceSideBlock_spinBlock
      m angleOfSide axisOfFaceSide f1 hf1 s1
  obtain ⟨c', a', hc', ha', hca, hB2⟩ :=
    realAxisFaceSideBlock_spinBlock
      m angleOfSide axisOfFaceSide f2 hf2 s2

  have hbb : b = b' := by
    apply vpt_injective m
    calc
      vpt b = (realAxisFaceSideEdge f0 s0).2 := hb
      _ = (realAxisFaceSideEdge f1 s1).1 := h01
      _ = vpt b' := hb'.symm
  subst b'

  have hcc : c = c' := by
    apply vpt_injective m
    calc
      vpt c = (realAxisFaceSideEdge f1 s1).2 := hc
      _ = (realAxisFaceSideEdge f2 s2).1 := h12
      _ = vpt c' := hc'.symm
  subst c'

  have haa : a = a' := by
    apply vpt_injective m
    calc
      vpt a = (realAxisFaceSideEdge f0 s0).1 := ha
      _ = (realAxisFaceSideEdge f2 s2).2 := h20.symm
      _ = vpt a' := ha'.symm
  subst a'

  have hba : b ≠ a := hab.symm
  have hac : a ≠ c := hca.symm

  have hB0' : ∀ v w : Vertex m,
      spinBlock B0 v w =
        if v = a ∧ w = b then -U0
        else if v = b ∧ w = a then -U0.conjTranspose else 0 := by
    intro v w
    simpa [B0, U0, realAxisFaceSideRotation] using hB0 v w

  have hB1' : ∀ v w : Vertex m,
      spinBlock B1 v w =
        if v = b ∧ w = c then -U1
        else if v = c ∧ w = b then -U1.conjTranspose else 0 := by
    intro v w
    simpa [B1, U1, realAxisFaceSideRotation] using hB1 v w

  have hB2' : ∀ v w : Vertex m,
      spinBlock B2 v w =
        if v = c ∧ w = a then -U2
        else if v = a ∧ w = c then -U2.conjTranspose else 0 := by
    intro v w
    simpa [B2, U2, realAxisFaceSideRotation] using hB2 v w

  have hB01 : ∀ v w : Vertex m,
      spinBlock (B0 * B1) v w =
        if v = a ∧ w = c then U0 * U1 else 0 := by
    intro v w
    rw [spinBlock_mul]
    by_cases hva : v = a
    · subst v
      by_cases hwc : w = c
      · subst w
        rw [Finset.sum_eq_single b]
        · have hleft : spinBlock B0 a b = -U0 := by
            rw [hB0' a b]
            simp [hab]
          have hright : spinBlock B1 b c = -U1 := by
            rw [hB1' b c]
            simp [hbc]
          rw [hleft, hright]
          simp
        · intro x hx hxb
          have hleft : spinBlock B0 a x = 0 := by
            rw [hB0' a x]
            simp [hxb, hab]
          rw [hleft]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ b)).elim
      · simp only [true_and, if_neg hwc]
        apply Finset.sum_eq_zero
        intro x hx
        by_cases hxb : x = b
        · subst x
          have hright : spinBlock B1 b w = 0 := by
            rw [hB1' b w]
            simp [hwc, hbc]
          rw [hB0' a b, hright]
          simp [hab]
        · have hleft : spinBlock B0 a x = 0 := by
            rw [hB0' a x]
            simp [hxb, hab]
          rw [hleft]
          simp
    · have hfalse : ¬ (v = a ∧ w = c) := by
        rintro ⟨hva', _⟩
        exact hva hva'
      simp only [if_neg hfalse]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hvb : v = b
      · subst v
        by_cases hxa : x = a
        · subst x
          have hleft : spinBlock B0 b a = -U0.conjTranspose := by
            rw [hB0' b a]
            simp [hba]
          have hright : spinBlock B1 a w = 0 := by
            rw [hB1' a w]
            simp [hab, hac]
          rw [hleft, hright]
          simp
        · have hleft : spinBlock B0 b x = 0 := by
            rw [hB0' b x]
            simp [hba, hxa]
          rw [hleft]
          simp
      · have hleft : spinBlock B0 v x = 0 := by
          rw [hB0' v x]
          simp [hva, hvb]
        rw [hleft]
        simp

  have hprod : ∀ v w : Vertex m,
      spinBlock (B0 * B1 * B2) v w =
        if v = a ∧ w = a then -(U0 * (U1 * U2)) else 0 := by
    intro v w
    rw [spinBlock_mul]
    by_cases hva : v = a
    · subst v
      by_cases hwa : w = a
      · subst w
        rw [Finset.sum_eq_single c]
        · have hleft : spinBlock (B0 * B1) a c = U0 * U1 := by
            rw [hB01 a c]
            simp
          have hright : spinBlock B2 c a = -U2 := by
            rw [hB2' c a]
            simp [hca]
          have hvalue :
              (U0 * U1) * (-U2) = -(U0 * (U1 * U2)) := by
            noncomm_ring
          rw [hleft, hright, hvalue]
          simp
        · intro x hx hxc
          have hleft : spinBlock (B0 * B1) a x = 0 := by
            rw [hB01 a x]
            simp [hxc]
          rw [hleft]
          simp
        · intro hnot
          exact (hnot (Finset.mem_univ c)).elim
      · simp only [true_and, if_neg hwa]
        apply Finset.sum_eq_zero
        intro x hx
        rw [hB01 a x]
        by_cases hxc : x = c
        · subst x
          have hright : spinBlock B2 c w = 0 := by
            rw [hB2' c w]
            simp [hwa, hca]
          rw [hright]
          simp
        · simp [hxc]
    · have hfalse : ¬ (v = a ∧ w = a) := by
        rintro ⟨hva', _⟩
        exact hva hva'
      simp only [if_neg hfalse]
      apply Finset.sum_eq_zero
      intro x hx
      rw [hB01 v x]
      simp [hva]

  calc
    Matrix.trace (B0 * B1 * B2) =
        ∑ v : Vertex m,
          Matrix.trace (spinBlock (B0 * B1 * B2) v v) := by
      simp [Matrix.trace, HilbertIndex, Fintype.sum_prod_type, spinBlock]
    _ = Matrix.trace (-(U0 * (U1 * U2))) := by
      rw [Finset.sum_eq_single a]
      · rw [hprod a a]
        simp
      · intro v hv hva
        rw [hprod v v]
        simp [hva]
      · intro hnot
        exact (hnot (Finset.mem_univ a)).elim
    _ = - Matrix.trace (U0 * U1 * U2) := by
      rw [Matrix.mul_assoc]
      simp


set_option maxHeartbeats 1000000 in
/-- Reversing a closed three-edge walk leaves its spin trace unchanged.
The edge blocks are self-adjoint and the SU(2) rotation product has real trace. -/
theorem realAxisFaceSideBlocks_reverse_cycle_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) =
    - Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) := by
  classical
  let B0 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0
  let B1 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1
  let B2 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2
  let U0 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0
  let U1 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1
  let U2 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2
  have hforward :
      Matrix.trace (B0 * B1 * B2) =
        - Matrix.trace (U0 * U1 * U2) := by
    simpa [B0, B1, B2, U0, U1, U2] using
      realAxisFaceSideBlocks_directed_cycle_trace
        m angleOfSide axisOfFaceSide f0 f1 f2
        hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  have hB0 : Matrix.conjTranspose B0 = B0 :=
    realAxisFaceSideBlock_hermitian
      m angleOfSide axisOfFaceSide f0 hf0 s0
  have hB1 : Matrix.conjTranspose B1 = B1 :=
    realAxisFaceSideBlock_hermitian
      m angleOfSide axisOfFaceSide f1 hf1 s1
  have hB2 : Matrix.conjTranspose B2 = B2 :=
    realAxisFaceSideBlock_hermitian
      m angleOfSide axisOfFaceSide f2 hf2 s2
  have hreverse :=
    trace_reverse_conj_of_selfAdjoint_list
      ([B0, B1, B2] :
        List (Matrix (HilbertIndex m) (HilbertIndex m) ℂ))
      (by
        intro M hM
        simp only [List.mem_cons, List.mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | hM
        · exact hB0
        · exact hB1
        · exact hB2
        · simp at hM)
  have hreverse_order :
      Matrix.trace (B2 * B1 * B0) =
        star (Matrix.trace (B0 * B1 * B2)) := by
    calc
      Matrix.trace (B2 * B1 * B0) =
          Matrix.trace
            (([B0, B1, B2] :
              List (Matrix (HilbertIndex m) (HilbertIndex m) ℂ)).reverse.prod) := by
        simp [Matrix.mul_assoc]
      _ = star
          (Matrix.trace
            (([B0, B1, B2] :
              List (Matrix (HilbertIndex m) (HilbertIndex m) ℂ)).prod) ) :=
        hreverse.symm
      _ = star (Matrix.trace (B0 * B1 * B2)) := by
        congr 1
        simp [Matrix.mul_assoc]
  have hU0 : SU2QuaternionForm U0 := by
    simpa [U0, realAxisFaceSideRotation] using
      realAxisRotation_quaternionForm
        (axisOfFaceSide f0 s0) (angleOfSide s0)
  have hU1 : SU2QuaternionForm U1 := by
    simpa [U1, realAxisFaceSideRotation] using
      realAxisRotation_quaternionForm
        (axisOfFaceSide f1 s1) (angleOfSide s1)
  have hU2 : SU2QuaternionForm U2 := by
    simpa [U2, realAxisFaceSideRotation] using
      realAxisRotation_quaternionForm
        (axisOfFaceSide f2 s2) (angleOfSide s2)
  have hUprod : SU2QuaternionForm (U0 * U1 * U2) :=
    SU2QuaternionForm_mul (SU2QuaternionForm_mul hU0 hU1) hU2
  have hreal :
      star (Matrix.trace (U0 * U1 * U2)) =
        Matrix.trace (U0 * U1 * U2) := by
    rcases hUprod with ⟨_, hdiag⟩
    simp [Matrix.trace, Fin.sum_univ_two, hdiag] <;> ring

  calc
    Matrix.trace (B2 * B1 * B0) =
        star (Matrix.trace (B0 * B1 * B2)) :=
      hreverse_order
    _ = star (-Matrix.trace (U0 * U1 * U2)) :=
      congrArg star hforward
    _ = -Matrix.trace (U0 * U1 * U2) := by
      simp [hreal]


/-- Cyclically rotating three factors preserves their matrix trace. -/
private theorem realAxis_trace_mul_three_cyclic
    {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℂ) :
    Matrix.trace (A * B * C) =
      Matrix.trace (B * C * A) := by
  calc
    Matrix.trace (A * B * C) =
        Matrix.trace (A * (B * C)) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.trace ((B * C) * A) :=
      Matrix.trace_mul_comm _ _

/-- All six orderings around a directed face-side triangle contribute
the same trace. Three are cyclic shifts; the other three reverse it. -/
theorem realAxisFaceSideBlocks_cycle_six_orderings_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) ∧
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) ∧
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) ∧
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) ∧
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) ∧
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1) =
      - Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) := by
  let B0 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0
  let B1 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1
  let B2 := realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2
  let U0 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0
  let U1 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1
  let U2 := realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2
  have hforward :
      Matrix.trace (B0 * B1 * B2) =
        - Matrix.trace (U0 * U1 * U2) := by
    simpa [B0, B1, B2, U0, U1, U2] using
      realAxisFaceSideBlocks_directed_cycle_trace
        m angleOfSide axisOfFaceSide f0 f1 f2
        hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  have hreverse :
      Matrix.trace (B2 * B1 * B0) =
        - Matrix.trace (U0 * U1 * U2) := by
    simpa [B0, B1, B2, U0, U1, U2] using
      realAxisFaceSideBlocks_reverse_cycle_trace
        m angleOfSide axisOfFaceSide f0 f1 f2
        hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  refine ⟨hforward, ?_, ?_, hreverse, ?_, ?_⟩
  · calc
      Matrix.trace (B1 * B2 * B0) =
          Matrix.trace (B0 * B1 * B2) :=
        (realAxis_trace_mul_three_cyclic B0 B1 B2).symm
      _ = - Matrix.trace (U0 * U1 * U2) := hforward
  · calc
      Matrix.trace (B2 * B0 * B1) =
          Matrix.trace (B0 * B1 * B2) :=
        realAxis_trace_mul_three_cyclic B2 B0 B1
      _ = - Matrix.trace (U0 * U1 * U2) := hforward
  · calc
      Matrix.trace (B1 * B0 * B2) =
          Matrix.trace (B2 * B1 * B0) :=
        (realAxis_trace_mul_three_cyclic B2 B1 B0).symm
      _ = - Matrix.trace (U0 * U1 * U2) := hreverse
  · calc
      Matrix.trace (B0 * B2 * B1) =
          Matrix.trace (B2 * B1 * B0) :=
        realAxis_trace_mul_three_cyclic B0 B2 B1
      _ = - Matrix.trace (U0 * U1 * U2) := hreverse


/-- The six ordered terms associated with one undirected
face-side triangle sum to six times its oriented SU(2) trace. -/
theorem realAxisFaceSideBlocks_cycle_six_orderings_sum
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) +
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) +
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1) +
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) +
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) +
    Matrix.trace
        (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
         realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1) =
      -6 * Matrix.trace
        (realAxisFaceSideRotation angleOfSide axisOfFaceSide f0 s0 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f1 s1 *
         realAxisFaceSideRotation angleOfSide axisOfFaceSide f2 s2) := by
  obtain ⟨h012, h120, h201, h210, h102, h021⟩ :=
    realAxisFaceSideBlocks_cycle_six_orderings_trace
      m angleOfSide axisOfFaceSide f0 f1 f2
      hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  rw [h012, h120, h201, h210, h102, h021]
  ring


/-- Sum of all six orderings of three face-side block occurrences. -/
noncomputable def realAxisFaceSideBlocks_sixOrderedTraceSum
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f0 f1 f2 : Face)
    (s0 s1 s2 : Fin 3) : ℂ :=
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) +
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) +
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1) +
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0) +
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2) +
  Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f0 s0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f2 s2 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f1 s1)

/-- The six ordered terms on every upward elementary face contribute
minus six times that face's oriented SU(2) triple trace. -/
theorem realAxisFaceSideBlocks_upward_cycle_six_sum
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) :
    realAxisFaceSideBlocks_sixOrderedTraceSum
      m angleOfSide axisOfFaceSide f f f 0 1 2 =
    -6 * Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide f 0 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f 1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f 2) := by
  simpa [realAxisFaceSideBlocks_sixOrderedTraceSum] using
    realAxisFaceSideBlocks_cycle_six_orderings_sum
      m angleOfSide axisOfFaceSide f f f hf hf hf
      0 1 2 (by rfl) (by rfl) (by rfl)

/-- The three oriented side blocks of one elementary face compose
around its directed cycle. -/
theorem realAxisFaceSideBlocks_cycle_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) :
    Matrix.trace
      (realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 0 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 1 *
       realAxisFaceSideBlock m angleOfSide axisOfFaceSide f 2) =
    - Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide f 0 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f 1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide f 2) := by
  exact realAxisFaceSideBlocks_directed_cycle_trace
    m angleOfSide axisOfFaceSide f f f hf hf hf 0 1 2
    (by rfl) (by rfl) (by rfl)


/-- The central downward triangle at level one is made from sides
of three different upward faces; its directed cycle is covered by the
general face-side block trace theorem. -/
theorem realAxisCentralDownCycle_trace
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3) :
    Matrix.trace
      (realAxisFaceSideBlock 1 angleOfSide axisOfFaceSide
          ((1, 0), (2, 0), (1, 1)) 2 *
       realAxisFaceSideBlock 1 angleOfSide axisOfFaceSide
          ((0, 0), (1, 0), (0, 1)) 1 *
       realAxisFaceSideBlock 1 angleOfSide axisOfFaceSide
          ((0, 1), (1, 1), (0, 2)) 0) =
    - Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide
          ((1, 0), (2, 0), (1, 1)) 2 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          ((0, 0), (1, 0), (0, 1)) 1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          ((0, 1), (1, 1), (0, 2)) 0) := by
  let fA : Face := ((0, 0), (1, 0), (0, 1))
  let fB : Face := ((1, 0), (2, 0), (1, 1))
  let fC : Face := ((0, 1), (1, 1), (0, 2))

  obtain ⟨gA, hgA, hA⟩ := face_corner_O 1
  have hgA' : gA = fA := by
    simpa [fA] using hA
  have hfA : fA ∈ facesExact 1 := hgA' ▸ hgA

  obtain ⟨gB, hgB, hB⟩ := face_corner_X 1
  have hgB' : gB = fB := by
    simpa [fB] using hB
  have hfB : fB ∈ facesExact 1 := hgB' ▸ hgB

  obtain ⟨gC, hgC, hC⟩ := face_corner_Y 1
  have hgC' : gC = fC := by
    simpa [fC] using hC
  have hfC : fC ∈ facesExact 1 := hgC' ▸ hgC

  have h2_ne0 : (2 : Fin 3) ≠ (0 : Fin 3) := by
    intro h
    have hval : (2 : ℕ) = 0 := congrArg Fin.val h
    omega

  have h2_ne1 : (2 : Fin 3) ≠ (1 : Fin 3) := by
    intro h
    have hval : (2 : ℕ) = 1 := congrArg Fin.val h
    omega

  have h1_ne0 : (1 : Fin 3) ≠ (0 : Fin 3) := by
    intro h
    have hval : (1 : ℕ) = 0 := congrArg Fin.val h
    omega

  have h01 :
      (realAxisFaceSideEdge fB 2).2 =
        (realAxisFaceSideEdge fA 1).1 := by
    simp [realAxisFaceSideEdge, fA, fB, h2_ne0, h2_ne1, h1_ne0]

  have h12 :
      (realAxisFaceSideEdge fA 1).2 =
        (realAxisFaceSideEdge fC 0).1 := by
    simp [realAxisFaceSideEdge, fA, fC, h1_ne0]

  have h20 :
      (realAxisFaceSideEdge fC 0).2 =
        (realAxisFaceSideEdge fB 2).1 := by
    simp [realAxisFaceSideEdge, fB, fC, h2_ne0, h2_ne1]

  simpa [fA, fB, fC] using
    realAxisFaceSideBlocks_directed_cycle_trace
      1 angleOfSide axisOfFaceSide fB fA fC
      hfB hfA hfC 2 1 0 h01 h12 h20



/-- Coordinate classification of every directed three-face-side cycle.
The three cyclic side orders describe one upward face; the other three
orders describe the three bases surrounding a downward triangular hole. -/
theorem realAxisFaceSideBlocks_cycle_base_shape
    (m : ℕ) (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    (
      s0 = 0 ∧ s1 = 1 ∧ s2 = 2 ∧
      f0.1.1 = f1.1.1 ∧ f0.1.2 = f1.1.2 ∧
      f1.1.1 = f2.1.1 ∧ f1.1.2 = f2.1.2
    ) ∨
    (
      s0 = 1 ∧ s1 = 2 ∧ s2 = 0 ∧
      f0.1.1 = f1.1.1 ∧ f0.1.2 = f1.1.2 ∧
      f1.1.1 = f2.1.1 ∧ f1.1.2 = f2.1.2
    ) ∨
    (
      s0 = 2 ∧ s1 = 0 ∧ s2 = 1 ∧
      f0.1.1 = f1.1.1 ∧ f0.1.2 = f1.1.2 ∧
      f1.1.1 = f2.1.1 ∧ f1.1.2 = f2.1.2
    ) ∨
    (
      s0 = 0 ∧ s1 = 2 ∧ s2 = 1 ∧
      f1.1.1 = f0.1.1 + 1 ∧
      f1.1.2 + 1 = f0.1.2 ∧
      f2.1.1 = f0.1.1 ∧
      f2.1.2 + 1 = f0.1.2
    ) ∨
    (
      s0 = 2 ∧ s1 = 1 ∧ s2 = 0 ∧
      f1.1.1 + 1 = f0.1.1 ∧
      f1.1.2 = f0.1.2 ∧
      f2.1.1 = f1.1.1 ∧
      f2.1.2 = f0.1.2 + 1
    ) ∨
    (
      s0 = 1 ∧ s1 = 0 ∧ s2 = 2 ∧
      f1.1.1 = f0.1.1 ∧
      f1.1.2 = f0.1.2 + 1 ∧
      f2.1.1 = f0.1.1 + 1 ∧
      f2.1.2 = f0.1.2
    ) := by
  have hfs0 := realAxisFace_vertices_shape m f0 hf0
  have hfs1 := realAxisFace_vertices_shape m f1 hf1
  have hfs2 := realAxisFace_vertices_shape m f2 hf2

  have h01x :
      (realAxisFaceSideEdge f0 s0).2.1 =
        (realAxisFaceSideEdge f1 s1).1.1 :=
    congrArg (fun p : Point => p.1) h01
  have h01y :
      (realAxisFaceSideEdge f0 s0).2.2 =
        (realAxisFaceSideEdge f1 s1).1.2 :=
    congrArg (fun p : Point => p.2) h01

  have h12x :
      (realAxisFaceSideEdge f1 s1).2.1 =
        (realAxisFaceSideEdge f2 s2).1.1 :=
    congrArg (fun p : Point => p.1) h12
  have h12y :
      (realAxisFaceSideEdge f1 s1).2.2 =
        (realAxisFaceSideEdge f2 s2).1.2 :=
    congrArg (fun p : Point => p.2) h12

  have h20x :
      (realAxisFaceSideEdge f2 s2).2.1 =
        (realAxisFaceSideEdge f0 s0).1.1 :=
    congrArg (fun p : Point => p.1) h20
  have h20y :
      (realAxisFaceSideEdge f2 s2).2.2 =
        (realAxisFaceSideEdge f0 s0).1.2 :=
    congrArg (fun p : Point => p.2) h20

  fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
  all_goals
    simp [realAxisFaceSideEdge,
      hfs0.1, hfs0.2,
      hfs1.1, hfs1.2,
      hfs2.1, hfs2.2]
      at h01x h01y h12x h12y h20x h20y ⊢ <;> omega

/-- The three upward unit faces surrounding the downward face
inside a parent face. -/
def realAxisFaceChild (f : Face) (i : Fin 3) : Face :=
  if i = 0 then
    (((2 * f.1.1, 2 * f.1.2),
      (2 * f.1.1 + 1, 2 * f.1.2),
      (2 * f.1.1, 2 * f.1.2 + 1)) : Face)
  else if i = 1 then
    (((2 * f.1.1 + 1, 2 * f.1.2),
      (2 * f.1.1 + 2, 2 * f.1.2),
      (2 * f.1.1 + 1, 2 * f.1.2 + 1)) : Face)
  else
    (((2 * f.1.1, 2 * f.1.2 + 1),
      (2 * f.1.1 + 1, 2 * f.1.2 + 1),
      (2 * f.1.1, 2 * f.1.2 + 2)) : Face)

/-- Child-face construction commutes with translations when the
translation vector is doubled. -/
theorem realAxisFaceChild_shift
    (s dx dy : ℕ) (f : Face) (i : Fin 3) :
    realAxisFaceChild (shiftFace s dx dy f) i =
      shiftFace (2 * s) dx dy (realAxisFaceChild f i) := by
  fin_cases i <;> ext <;>
    simp [realAxisFaceChild, shiftFace, shiftPoint] <;> ring

/-- Inclusion of an unshifted face list into the next level. -/
private theorem realAxisFacesExact_copyA
    (n : ℕ) {g : Face} (hg : g ∈ facesExact n) :
    g ∈ facesExact (n + 1) := by
  simp only [facesExact, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl
    ⟨g, hg, by rw [shiftFace_zero']⟩)

/-- Inclusion of the horizontally shifted face list into the next level. -/
private theorem realAxisFacesExact_copyB
    (n : ℕ) {g : Face} (hg : g ∈ facesExact n) :
    shiftFace (2 ^ n) 1 0 g ∈ facesExact (n + 1) := by
  simp only [facesExact, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨g, hg, rfl⟩)

/-- Inclusion of the vertically shifted face list into the next level. -/
private theorem realAxisFacesExact_copyC
    (n : ℕ) {g : Face} (hg : g ∈ facesExact n) :
    shiftFace (2 ^ n) 0 1 g ∈ facesExact (n + 1) := by
  simp only [facesExact, List.mem_append, List.mem_map]
  exact Or.inr ⟨g, hg, rfl⟩

/-- Every child face of a level-m face belongs to the exact
face list at level m+1. -/
theorem realAxisFaceChild_mem
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m) (i : Fin 3) :
    realAxisFaceChild f i ∈ facesExact (m + 1) := by
  induction m generalizing f with
  | zero =>
      simp [facesExact] at hf
      rcases hf with rfl
      fin_cases i <;> decide
  | succ m ih =>
      simp only [facesExact, List.mem_append, List.mem_map] at hf
      rcases hf with
        (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) |
        ⟨g, hg, rfl⟩
      · have hc := ih g hg
        rw [realAxisFaceChild_shift, shiftFace_zero']
        exact realAxisFacesExact_copyA (m + 1) hc
      · have hc := ih g hg
        rw [realAxisFaceChild_shift]
        have hs : 2 * 2 ^ m = 2 ^ (m + 1) := by
          rw [pow_succ]
          ring
        rw [hs]
        exact realAxisFacesExact_copyB (m + 1) hc
      · have hc := ih g hg
        rw [realAxisFaceChild_shift]
        have hs : 2 * 2 ^ m = 2 ^ (m + 1) := by
          rw [pow_succ]
          ring
        rw [hs]
        exact realAxisFacesExact_copyC (m + 1) hc


/-- The six ordered terms around each downward hole contribute minus
six times the oriented SU(2) trace of its three child-face sides. -/
theorem realAxisFaceSideBlocks_downward_cycle_six_sum
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) :
    realAxisFaceSideBlocks_sixOrderedTraceSum
      (m + 1) angleOfSide axisOfFaceSide
      (realAxisFaceChild f 1)
      (realAxisFaceChild f 0)
      (realAxisFaceChild f 2) 2 1 0 =
    -6 * Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 1) 2 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 0) 1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 2) 0) := by
  let fA : Face := realAxisFaceChild f 0
  let fB : Face := realAxisFaceChild f 1
  let fC : Face := realAxisFaceChild f 2
  have hfA : fA ∈ facesExact (m + 1) := by
    simpa [fA] using realAxisFaceChild_mem m f hf 0
  have hfB : fB ∈ facesExact (m + 1) := by
    simpa [fB] using realAxisFaceChild_mem m f hf 1
  have hfC : fC ∈ facesExact (m + 1) := by
    simpa [fC] using realAxisFaceChild_mem m f hf 2
  have h2_ne0 : (2 : Fin 3) ≠ (0 : Fin 3) := by decide
  have h2_ne1 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
  have h1_ne0 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide
  have h01 :
      (realAxisFaceSideEdge fB 2).2 =
        (realAxisFaceSideEdge fA 1).1 := by
    simp [realAxisFaceSideEdge, fA, fB, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  have h12 :
      (realAxisFaceSideEdge fA 1).2 =
        (realAxisFaceSideEdge fC 0).1 := by
    simp [realAxisFaceSideEdge, fA, fC, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  have h20 :
      (realAxisFaceSideEdge fC 0).2 =
        (realAxisFaceSideEdge fB 2).1 := by
    simp [realAxisFaceSideEdge, fB, fC, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  simpa [realAxisFaceSideBlocks_sixOrderedTraceSum, fA, fB, fC] using
    realAxisFaceSideBlocks_cycle_six_orderings_sum
      (m + 1) angleOfSide axisOfFaceSide
      fB fA fC hfB hfA hfC 2 1 0 h01 h12 h20

/-- Every face at level m+1 is one of the three children of a face
at level m. This is the inverse decomposition to realAxisFaceChild_mem. -/
theorem realAxisFace_is_child
    (m : ℕ) (f : Face) (hf : f ∈ facesExact (m + 1)) :
    ∃ p ∈ facesExact m, ∃ i : Fin 3,
      realAxisFaceChild p i = f := by
  induction m generalizing f with
  | zero =>
      simp only [facesExact, List.mem_append, List.mem_map] at hf
      rcases hf with
        (⟨g, hg, hgf⟩ | ⟨g, hg, hgf⟩) |
        ⟨g, hg, hgf⟩
      · have hg' :
            g = (((0, 0), (1, 0), (0, 1)) : Face) := by
          simpa [facesExact] using hg
        subst g
        refine ⟨((0, 0), (1, 0), (0, 1)),
          by simp [facesExact], (0 : Fin 3), ?_⟩
        simpa [realAxisFaceChild, shiftFace, shiftPoint] using hgf
      · have hg' :
            g = (((0, 0), (1, 0), (0, 1)) : Face) := by
          simpa [facesExact] using hg
        subst g
        refine ⟨((0, 0), (1, 0), (0, 1)),
          by simp [facesExact], (1 : Fin 3), ?_⟩
        simpa [realAxisFaceChild, shiftFace, shiftPoint] using hgf
      · have hg' :
            g = (((0, 0), (1, 0), (0, 1)) : Face) := by
          simpa [facesExact] using hg
        subst g
        refine ⟨((0, 0), (1, 0), (0, 1)),
          by simp [facesExact], (2 : Fin 3), ?_⟩
        simpa [realAxisFaceChild, shiftFace, shiftPoint] using hgf
  | succ m ih =>
      change f ∈
        (facesExact (m + 1)).map (shiftFace (2^(m+1)) 0 0) ++
        (facesExact (m + 1)).map (shiftFace (2^(m+1)) 1 0) ++
        (facesExact (m + 1)).map (shiftFace (2^(m+1)) 0 1) at hf
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with
        (⟨g, hg, hgf⟩ | ⟨g, hg, hgf⟩) | ⟨g, hg, hgf⟩
      · obtain ⟨p, hp, i, hpi⟩ := ih g hg
        refine ⟨p, ?_, i, ?_⟩
        · simp only [facesExact, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl ⟨p, hp, by rw [shiftFace_zero']⟩)
        · calc
            realAxisFaceChild p i = g := hpi
            _ = shiftFace (2^(m+1)) 0 0 g := by
              simp [shiftFace, shiftPoint]
            _ = f := hgf
      · obtain ⟨p, hp, i, hpi⟩ := ih g hg
        refine ⟨shiftFace (2^m) 1 0 p, ?_, i, ?_⟩
        · simp only [facesExact, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
        · have hs : 2 * 2^m = 2^(m+1) := by
            rw [pow_succ]
            ring
          calc
            realAxisFaceChild (shiftFace (2^m) 1 0 p) i =
                shiftFace (2 * 2^m) 1 0 (realAxisFaceChild p i) :=
              realAxisFaceChild_shift (2^m) 1 0 p i
            _ = shiftFace (2^(m+1)) 1 0 (realAxisFaceChild p i) := by
              rw [hs]
            _ = shiftFace (2^(m+1)) 1 0 g := by
              rw [hpi]
            _ = f := hgf
      · obtain ⟨p, hp, i, hpi⟩ := ih g hg
        refine ⟨shiftFace (2^m) 0 1 p, ?_, i, ?_⟩
        · simp only [facesExact, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hp, rfl⟩
        · have hs : 2 * 2^m = 2^(m+1) := by
            rw [pow_succ]
            ring
          calc
            realAxisFaceChild (shiftFace (2^m) 0 1 p) i =
                shiftFace (2 * 2^m) 0 1 (realAxisFaceChild p i) :=
              realAxisFaceChild_shift (2^m) 0 1 p i
            _ = shiftFace (2^(m+1)) 0 1 (realAxisFaceChild p i) := by
              rw [hs]
            _ = shiftFace (2^(m+1)) 0 1 g := by
              rw [hpi]
            _ = f := hgf


/-- No exact face at positive level has both base coordinates odd.
The three child positions have parity (even,even), (odd,even),
and (even,odd). -/
theorem realAxisFace_base_not_odd_odd
    (m : ℕ) (f : Face) (hf : f ∈ facesExact m)
    (hm : 0 < m) :
    ¬ (f.1.1 % 2 = 1 ∧ f.1.2 % 2 = 1) := by
  have hlevel : m - 1 + 1 = m := by omega
  have hf' : f ∈ facesExact ((m - 1) + 1) := by
    rw [hlevel]
    exact hf
  obtain ⟨p, hp, i, hchild⟩ :=
    realAxisFace_is_child (m - 1) f hf'
  rw [← hchild]
  fin_cases i <;> simp [realAxisFaceChild] <;> omega



/-- For a fixed child index, the child-face map is injective
on exact parent faces. -/
theorem realAxisFaceChild_injective
    (m : ℕ) {p q : Face}
    (hp : p ∈ facesExact m) (hq : q ∈ facesExact m)
    (i : Fin 3)
    (h : realAxisFaceChild p i = realAxisFaceChild q i) :
    p = q := by
  apply realAxisFace_eq_of_base m hp hq
  have hx : p.1.1 = q.1.1 := by
    have hx' := congrArg (fun f : Face => f.1.1) h
    fin_cases i <;>
      simp [realAxisFaceChild] at hx' ⊢ <;> omega
  have hy : p.1.2 = q.1.2 := by
    have hy' := congrArg (fun f : Face => f.1.2) h
    fin_cases i <;>
      simp [realAxisFaceChild] at hy' ⊢ <;> omega
  exact Prod.ext hx hy

/-- A directed chain of side occurrences 2,1,0 at positive level
is formed by the right, lower-left, and upper-left children of one
common parent face. -/
theorem realAxisFaceSideBlocks_down_chain_parent
    (m : ℕ) (hm : 0 < m)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (h01 :
      (realAxisFaceSideEdge f0 2).2 =
        (realAxisFaceSideEdge f1 1).1)
    (h12 :
      (realAxisFaceSideEdge f1 1).2 =
        (realAxisFaceSideEdge f2 0).1) :
    ∃ p ∈ facesExact (m - 1),
      f0 = realAxisFaceChild p 1 ∧
      f1 = realAxisFaceChild p 0 ∧
      f2 = realAxisFaceChild p 2 := by
  have hfs0 := realAxisFace_vertices_shape m f0 hf0
  have hfs1 := realAxisFace_vertices_shape m f1 hf1
  have hfs2 := realAxisFace_vertices_shape m f2 hf2

  have h2_ne0 : (2 : Fin 3) ≠ (0 : Fin 3) := by decide
  have h2_ne1 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
  have h1_ne0 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide

  have h01x : f0.1.1 = f1.1.1 + 1 := by
    have hx := congrArg (fun p : Point => p.1) h01
    simpa [realAxisFaceSideEdge, h2_ne0, h2_ne1,
      h1_ne0, hfs1.1] using hx

  have h01y : f0.1.2 = f1.1.2 := by
    have hy := congrArg (fun p : Point => p.2) h01
    simpa [realAxisFaceSideEdge, h2_ne0, h2_ne1,
      h1_ne0, hfs1.1] using hy

  have h12x : f1.1.1 = f2.1.1 := by
    have hx := congrArg (fun p : Point => p.1) h12
    simpa [realAxisFaceSideEdge, h1_ne0, hfs1.2] using hx

  have h12y : f1.1.2 + 1 = f2.1.2 := by
    have hy := congrArg (fun p : Point => p.2) h12
    simpa [realAxisFaceSideEdge, h1_ne0, hfs1.2] using hy

  have hnot0 :=
    realAxisFace_base_not_odd_odd m f0 hf0 hm
  have hnot1 :=
    realAxisFace_base_not_odd_odd m f1 hf1 hm
  have hnot2 :=
    realAxisFace_base_not_odd_odd m f2 hf2 hm

  have hx_even : f1.1.1 % 2 = 0 := by
    by_contra hx_ne
    have hx_odd : f1.1.1 % 2 = 1 := by omega
    by_cases hy_odd : f1.1.2 % 2 = 1
    · exact hnot1 ⟨hx_odd, hy_odd⟩
    · have hf2x : f2.1.1 % 2 = 1 := by
        rw [← h12x]
        exact hx_odd
      have hf2y : f2.1.2 % 2 = 1 := by
        rw [← h12y]
        omega
      exact hnot2 ⟨hf2x, hf2y⟩

  have hy_even : f1.1.2 % 2 = 0 := by
    by_contra hy_ne
    have hy_odd : f1.1.2 % 2 = 1 := by omega
    have hf0x : f0.1.1 % 2 = 1 := by
      rw [h01x]
      omega
    have hf0y : f0.1.2 % 2 = 1 := by
      rw [h01y]
      exact hy_odd
    exact hnot0 ⟨hf0x, hf0y⟩

  have hlevel : m - 1 + 1 = m := by omega
  have hf1' : f1 ∈ facesExact ((m - 1) + 1) := by
    rw [hlevel]
    exact hf1

  obtain ⟨p, hp, i, hchild⟩ :=
    realAxisFace_is_child (m - 1) f1 hf1'

  have hi : i = (0 : Fin 3) := by
    fin_cases i
    · rfl
    · have hx := congrArg (fun g : Face => g.1.1) hchild
      simp [realAxisFaceChild] at hx
      omega
    · have hy := congrArg (fun g : Face => g.1.2) hchild
      simp [realAxisFaceChild] at hy
      omega

  subst i

  have hpx : 2 * p.1.1 = f1.1.1 := by
    have hx := congrArg (fun g : Face => g.1.1) hchild
    simpa [realAxisFaceChild] using hx

  have hpy : 2 * p.1.2 = f1.1.2 := by
    have hy := congrArg (fun g : Face => g.1.2) hchild
    simpa [realAxisFaceChild] using hy

  have hbase0 :
      (realAxisFaceChild p 1).1 = f0.1 := by
    apply Prod.ext
    · calc
        (realAxisFaceChild p 1).1.1 =
            2 * p.1.1 + 1 := by
              simp [realAxisFaceChild]
        _ = f1.1.1 + 1 := by rw [hpx]
        _ = f0.1.1 := h01x.symm
    · calc
        (realAxisFaceChild p 1).1.2 =
            2 * p.1.2 := by
              simp [realAxisFaceChild]
        _ = f1.1.2 := hpy
        _ = f0.1.2 := h01y.symm

  have hbase2 :
      (realAxisFaceChild p 2).1 = f2.1 := by
    apply Prod.ext
    · calc
        (realAxisFaceChild p 2).1.1 =
            2 * p.1.1 := by
              simp [realAxisFaceChild]
        _ = f1.1.1 := hpx
        _ = f2.1.1 := h12x
    · calc
        (realAxisFaceChild p 2).1.2 =
            2 * p.1.2 + 1 := by
              simp [realAxisFaceChild]
        _ = f1.1.2 + 1 := by rw [hpy]
        _ = f2.1.2 := h12y

  have hfChild1 :
      realAxisFaceChild p 1 ∈ facesExact m := by
    rw [← hlevel]
    exact realAxisFaceChild_mem (m - 1) p hp 1

  have hfChild2 :
      realAxisFaceChild p 2 ∈ facesExact m := by
    rw [← hlevel]
    exact realAxisFaceChild_mem (m - 1) p hp 2

  have heq0 :
      realAxisFaceChild p 1 = f0 :=
    realAxisFace_eq_of_base m hfChild1 hf0 hbase0

  have heq2 :
      realAxisFaceChild p 2 = f2 :=
    realAxisFace_eq_of_base m hfChild2 hf2 hbase2
  exact ⟨p, hp, heq0.symm, hchild.symm, heq2.symm⟩



/-- The common parent of a directed downward side cycle is unique. -/
theorem realAxisFaceSideBlocks_down_chain_parent_unique
    (m : ℕ) (hm : 0 < m)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (h01 :
      (realAxisFaceSideEdge f0 2).2 =
        (realAxisFaceSideEdge f1 1).1)
    (h12 :
      (realAxisFaceSideEdge f1 1).2 =
        (realAxisFaceSideEdge f2 0).1) :
    ∃! p : Face,
      p ∈ facesExact (m - 1) ∧
      f0 = realAxisFaceChild p 1 ∧
      f1 = realAxisFaceChild p 0 ∧
      f2 = realAxisFaceChild p 2 := by
  obtain ⟨p, hp, h0, h1, h2⟩ :=
    realAxisFaceSideBlocks_down_chain_parent
      m hm f0 f1 f2 hf0 hf1 hf2 h01 h12
  refine ⟨p, ⟨hp, h0, h1, h2⟩, ?_⟩
  intro q hq
  exact (realAxisFaceChild_injective (m - 1) hp hq.1 0
    (h1.symm.trans hq.2.2.1)).symm

/-- Every directed three-side cycle at positive level is either the
oriented boundary of one upward face or the boundary of the downward
hole associated with one parent face. The six side orders are listed
explicitly, with their corresponding child-face assignments. -/
theorem realAxisFaceSideBlocks_cycle_parent_classification
    (m : ℕ) (hm : 0 < m)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    (s0 = 0 ∧ s1 = 1 ∧ s2 = 2 ∧ f0 = f1 ∧ f1 = f2) ∨
    (s0 = 1 ∧ s1 = 2 ∧ s2 = 0 ∧ f0 = f1 ∧ f1 = f2) ∨
    (s0 = 2 ∧ s1 = 0 ∧ s2 = 1 ∧ f0 = f1 ∧ f1 = f2) ∨
    (∃ p ∈ facesExact (m - 1),
      s0 = 0 ∧ s1 = 2 ∧ s2 = 1 ∧
      f0 = realAxisFaceChild p 2 ∧
      f1 = realAxisFaceChild p 1 ∧
      f2 = realAxisFaceChild p 0) ∨
    (∃ p ∈ facesExact (m - 1),
      s0 = 2 ∧ s1 = 1 ∧ s2 = 0 ∧
      f0 = realAxisFaceChild p 1 ∧
      f1 = realAxisFaceChild p 0 ∧
      f2 = realAxisFaceChild p 2) ∨
    (∃ p ∈ facesExact (m - 1),
      s0 = 1 ∧ s1 = 0 ∧ s2 = 2 ∧
      f0 = realAxisFaceChild p 0 ∧
      f1 = realAxisFaceChild p 2 ∧
      f2 = realAxisFaceChild p 1) := by
  have hshape :=
    realAxisFaceSideBlocks_cycle_base_shape
      m f0 f1 f2 hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  rcases hshape with h012 | h120 | h201 | h021 | h210 | h102
  · rcases h012 with
      ⟨hs0, hs1, hs2, hx01, hy01, hx12, hy12⟩
    have hbase01 : f0.1 = f1.1 := Prod.ext hx01 hy01
    have hbase12 : f1.1 = f2.1 := Prod.ext hx12 hy12
    have heq01 :=
      realAxisFace_eq_of_base m hf0 hf1 hbase01
    have heq12 :=
      realAxisFace_eq_of_base m hf1 hf2 hbase12
    exact Or.inl ⟨hs0, hs1, hs2, heq01, heq12⟩
  · rcases h120 with
      ⟨hs0, hs1, hs2, hx01, hy01, hx12, hy12⟩
    have hbase01 : f0.1 = f1.1 := Prod.ext hx01 hy01
    have hbase12 : f1.1 = f2.1 := Prod.ext hx12 hy12
    have heq01 :=
      realAxisFace_eq_of_base m hf0 hf1 hbase01
    have heq12 :=
      realAxisFace_eq_of_base m hf1 hf2 hbase12
    exact Or.inr (Or.inl ⟨hs0, hs1, hs2, heq01, heq12⟩)
  · rcases h201 with
      ⟨hs0, hs1, hs2, hx01, hy01, hx12, hy12⟩
    have hbase01 : f0.1 = f1.1 := Prod.ext hx01 hy01
    have hbase12 : f1.1 = f2.1 := Prod.ext hx12 hy12
    have heq01 :=
      realAxisFace_eq_of_base m hf0 hf1 hbase01
    have heq12 :=
      realAxisFace_eq_of_base m hf1 hf2 hbase12
    exact Or.inr (Or.inr (Or.inl ⟨hs0, hs1, hs2, heq01, heq12⟩))
  · rcases h021 with
      ⟨hs0, hs1, hs2, hx10, hy10, hx20, hy20⟩
    obtain ⟨p, hp, hf1p, hf2p, hf0p⟩ :=
      realAxisFaceSideBlocks_down_chain_parent
        m hm f1 f2 f0 hf1 hf2 hf0
        (by simpa [hs1, hs2] using h12)
        (by simpa [hs2, hs0] using h20)
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p, hp, hs0, hs1, hs2, hf0p, hf1p, hf2p⟩)))
  · rcases h210 with
      ⟨hs0, hs1, hs2, hx10, hy10, hx20, hy20⟩
    obtain ⟨p, hp, hf0p, hf1p, hf2p⟩ :=
      realAxisFaceSideBlocks_down_chain_parent
        m hm f0 f1 f2 hf0 hf1 hf2
        (by simpa [hs0, hs1] using h01)
        (by simpa [hs1, hs2] using h12)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p, hp, hs0, hs1, hs2, hf0p, hf1p, hf2p⟩))))
  · rcases h102 with
      ⟨hs0, hs1, hs2, hx10, hy10, hx20, hy20⟩
    obtain ⟨p, hp, hf2p, hf0p, hf1p⟩ :=
      realAxisFaceSideBlocks_down_chain_parent
        m hm f2 f0 f1 hf2 hf0 hf1
        (by simpa [hs2, hs0] using h20)
        (by simpa [hs0, hs1] using h01)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p, hp, hs0, hs1, hs2, hf0p, hf1p, hf2p⟩))))


/-- Every directed three-side cycle has a unique parent face in each
downward-hole orientation. Upward cycles are the boundary of one face. -/
theorem realAxisFaceSideBlocks_cycle_parent_classification_unique
    (m : ℕ) (hm : 0 < m)
    (f0 f1 f2 : Face)
    (hf0 : f0 ∈ facesExact m)
    (hf1 : f1 ∈ facesExact m)
    (hf2 : f2 ∈ facesExact m)
    (s0 s1 s2 : Fin 3)
    (h01 :
      (realAxisFaceSideEdge f0 s0).2 =
        (realAxisFaceSideEdge f1 s1).1)
    (h12 :
      (realAxisFaceSideEdge f1 s1).2 =
        (realAxisFaceSideEdge f2 s2).1)
    (h20 :
      (realAxisFaceSideEdge f2 s2).2 =
        (realAxisFaceSideEdge f0 s0).1) :
    (s0 = 0 ∧ s1 = 1 ∧ s2 = 2 ∧ f0 = f1 ∧ f1 = f2) ∨
    (s0 = 1 ∧ s1 = 2 ∧ s2 = 0 ∧ f0 = f1 ∧ f1 = f2) ∨
    (s0 = 2 ∧ s1 = 0 ∧ s2 = 1 ∧ f0 = f1 ∧ f1 = f2) ∨
    (s0 = 0 ∧ s1 = 2 ∧ s2 = 1 ∧
      ∃! p : Face,
        p ∈ facesExact (m - 1) ∧
        f0 = realAxisFaceChild p 2 ∧
        f1 = realAxisFaceChild p 1 ∧
        f2 = realAxisFaceChild p 0) ∨
    (s0 = 2 ∧ s1 = 1 ∧ s2 = 0 ∧
      ∃! p : Face,
        p ∈ facesExact (m - 1) ∧
        f0 = realAxisFaceChild p 1 ∧
        f1 = realAxisFaceChild p 0 ∧
        f2 = realAxisFaceChild p 2) ∨
    (s0 = 1 ∧ s1 = 0 ∧ s2 = 2 ∧
      ∃! p : Face,
        p ∈ facesExact (m - 1) ∧
        f0 = realAxisFaceChild p 0 ∧
        f1 = realAxisFaceChild p 2 ∧
        f2 = realAxisFaceChild p 1) := by
  have hclass :=
    realAxisFaceSideBlocks_cycle_parent_classification
      m hm f0 f1 f2 hf0 hf1 hf2 s0 s1 s2 h01 h12 h20
  rcases hclass with h012 | h120 | h201 | h021 | h210 | h102
  · exact Or.inl h012
  · exact Or.inr (Or.inl h120)
  · exact Or.inr (Or.inr (Or.inl h201))
  · rcases h021 with
      ⟨p, hp, hs0, hs1, hs2, hf0p, hf1p, hf2p⟩
    obtain ⟨q, hq, hq_unique⟩ :=
      realAxisFaceSideBlocks_down_chain_parent_unique
        m hm f1 f2 f0 hf1 hf2 hf0
        (by simpa [hs1, hs2] using h12)
        (by simpa [hs2, hs0] using h20)
    refine Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hs0, hs1, hs2, ⟨q, ?_, ?_⟩⟩)))
    · exact ⟨hq.1, hq.2.2.2, hq.2.1, hq.2.2.1⟩
    · intro r hr
      exact hq_unique r
        ⟨hr.1, hr.2.2.1, hr.2.2.2, hr.2.1⟩
  · rcases h210 with
      ⟨p, hp, hs0, hs1, hs2, hf0p, hf1p, hf2p⟩
    obtain ⟨q, hq, hq_unique⟩ :=
      realAxisFaceSideBlocks_down_chain_parent_unique
        m hm f0 f1 f2 hf0 hf1 hf2
        (by simpa [hs0, hs1] using h01)
        (by simpa [hs1, hs2] using h12)
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hs0, hs1, hs2, ⟨q, hq, hq_unique⟩⟩))))
  · rcases h102 with
      ⟨p, hp, hs0, hs1, hs2, hf2p, hf0p, hf1p⟩
    obtain ⟨q, hq, hq_unique⟩ :=
      realAxisFaceSideBlocks_down_chain_parent_unique
        m hm f2 f0 f1 hf2 hf0 hf1
        (by simpa [hs2, hs0] using h20)
        (by simpa [hs0, hs1] using h01)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hs0, hs1, hs2, ⟨q, ?_, ?_⟩⟩))))
    · exact ⟨hq.1, hq.2.2.1, hq.2.2.2, hq.2.1⟩
    · intro r hr
      exact hq_unique r
        ⟨hr.1, hr.2.2.2, hr.2.1, hr.2.2.1⟩


/-- The three sides facing the central downward triangular hole
form a directed cycle for every parent face and every level. -/
theorem realAxisDownFaceSideBlocks_cycle_trace
    (m : ℕ)
    (angleOfSide : Fin 3 → ℝ)
    (axisOfFaceSide : Face → Fin 3 → RealAxis3)
    (f : Face) (hf : f ∈ facesExact m) :
    Matrix.trace
      (realAxisFaceSideBlock (m + 1) angleOfSide axisOfFaceSide
          (realAxisFaceChild f 1) 2 *
       realAxisFaceSideBlock (m + 1) angleOfSide axisOfFaceSide
          (realAxisFaceChild f 0) 1 *
       realAxisFaceSideBlock (m + 1) angleOfSide axisOfFaceSide
          (realAxisFaceChild f 2) 0) =
    - Matrix.trace
      (realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 1) 2 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 0) 1 *
       realAxisFaceSideRotation angleOfSide axisOfFaceSide
          (realAxisFaceChild f 2) 0) := by
  let fA : Face := realAxisFaceChild f 0
  let fB : Face := realAxisFaceChild f 1
  let fC : Face := realAxisFaceChild f 2
  have hfA : fA ∈ facesExact (m + 1) := by
    simpa [fA] using realAxisFaceChild_mem m f hf 0
  have hfB : fB ∈ facesExact (m + 1) := by
    simpa [fB] using realAxisFaceChild_mem m f hf 1
  have hfC : fC ∈ facesExact (m + 1) := by
    simpa [fC] using realAxisFaceChild_mem m f hf 2
  have h2_ne0 : (2 : Fin 3) ≠ (0 : Fin 3) := by decide
  have h2_ne1 : (2 : Fin 3) ≠ (1 : Fin 3) := by decide
  have h1_ne0 : (1 : Fin 3) ≠ (0 : Fin 3) := by decide
  have h01 :
      (realAxisFaceSideEdge fB 2).2 =
        (realAxisFaceSideEdge fA 1).1 := by
    simp [realAxisFaceSideEdge, fA, fB, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  have h12 :
      (realAxisFaceSideEdge fA 1).2 =
        (realAxisFaceSideEdge fC 0).1 := by
    simp [realAxisFaceSideEdge, fA, fC, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  have h20 :
      (realAxisFaceSideEdge fC 0).2 =
        (realAxisFaceSideEdge fB 2).1 := by
    simp [realAxisFaceSideEdge, fB, fC, realAxisFaceChild,
      h2_ne0, h2_ne1, h1_ne0]
  simpa [fA, fB, fC] using
    realAxisFaceSideBlocks_directed_cycle_trace
      (m + 1) angleOfSide axisOfFaceSide
      fB fA fC hfB hfA hfC 2 1 0 h01 h12 h20


end EvgenyTheorem
