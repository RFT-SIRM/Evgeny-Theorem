import EvgenyTheorem.H4Rotations
import EvgenyTheorem.SimplexBlockCount

/-!
# The H⁴ defect of one block `SG_d(1)`

Section 3 of `docs/SG_SIMPLEX_H4_PROOF.md` for a single block (the case `m = 1`). The three graph
conditions of `SimplexBlock.lean` allow `trace_defect_H4_rotations` to be applied to the block; the
resulting sum over closed 4-walks is split into the walks whose first and third edges are designated
and those whose second and fourth edges are designated, and each part is evaluated with
`sum_closed_walks` (the table of `closes_iff`).

If the cell `i` carries the rotation about the axis `cellAx i` by the angle `θ` on its designated
edge, and the control carries the rotation about one fixed axis, then

  `Tr H⁴ - Tr H_C⁴ = 4 ∑_{i ≠ j, {i,j} ≠ {0,1}} (-2 sin²(θ/2) (1 - cellAx i · cellAx j))`.
-/

namespace EvgenyTheorem
namespace SimplexBlock

open Matrix

variable {n : Nat}

/-- Four nested sums of a sum of two summands. -/
theorem sum4_add {α : Type*} [Fintype α] (T U : α → α → α → α → ℂ) :
    ∑ x, ∑ w, ∑ z, ∑ y, (T x y z w + U x y z w) =
      ∑ x, ∑ w, ∑ z, ∑ y, T x y z w + ∑ x, ∑ w, ∑ z, ∑ y, U x y z w := by
  first
    | (rw [← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl (fun x _ => ?_)
       rw [← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl (fun w _ => ?_)
       rw [← Finset.sum_add_distrib]
       refine Finset.sum_congr rfl (fun z _ => ?_)
       rw [← Finset.sum_add_distrib])
    | (simp only [Finset.sum_add_distrib]; done)
    | (simp [Finset.sum_add_distrib]; done)

/-- The axis of an edge of the block: the axis of its cell. -/
def blockAx (cellAx : Nat → RealAxis3) (p q : V n) : RealAxis3 := cellAx (cellIdx p q)

/-- The contribution `-2 sin²(θ/2) (1 - n · m)` of a pair of opposite designated edges. -/
noncomputable def blockVal (cellAx : Nat → RealAxis3) (θ : ℝ) (a b c e : V n) : ℂ :=
  -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
    (1 - Complex.ofReal
      (axisDot (desAx des (blockAx cellAx) a b) (desAx des (blockAx cellAx) c e)))

/-- The summand restricted to closed walks whose first and third edges are designated. -/
noncomputable def blockU (cellAx : Nat → RealAxis3) (θ : ℝ) (x y z w : V n) : ℂ :=
  if Dd x y ∧ Dd z w ∧ Cl x y z w then blockVal cellAx θ x y z w else 0

/-- The sum over the admissible ordered pairs of cells. -/
noncomputable def pairSum (cellAx : Nat → RealAxis3) (θ : ℝ) (n : Nat) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (cellAx i.val) (cellAx j.val)))
    else 0)

/-- On a traversal of the cell `i`, the axis of the designated edge is the axis of the cell. -/
theorem desAx_tr (hn : 2 ≤ n) (cellAx : Nat → RealAxis3) (i : Fin n) (e : Bool) :
    desAx des (blockAx cellAx) (tr hn i e).1 (tr hn i e).2 = cellAx i.val := by
  have h1 := des_src_tgt hn i
  have h2 := des_asymm _ _ h1
  have h3 := cellIdx_src_tgt hn i
  cases e
  · simp [desAx, blockAx, tr, h1, h3]
  · simp [desAx, blockAx, tr, h2, h3]

/-- The summand of `trace_defect_H4_rotations` is the sum of the two kinds of designated pairs. -/
theorem split_term (FA : V n → V n → V n → V n → ℂ) (x y z w : V n) :
    (if x ≠ z ∧ y ≠ w then
      (if adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w then FA x y z w
       else if adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x then FA y z w x
       else 0)
     else 0) =
    (if Dd x y ∧ Dd z w ∧ Cl x y z w then FA x y z w else 0) +
    (if Dd y z ∧ Dd w x ∧ Cl y z w x then FA y z w x else 0) := by
  have hAiff : ((x ≠ z ∧ y ≠ w) ∧ (adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w)) ↔
      (Dd x y ∧ Dd z w ∧ Cl x y z w) := by
    unfold Cl
    constructor
    · rintro ⟨⟨hxz, hyw⟩, h2, h4, a1, a3⟩
      exact ⟨a1, a3, h2, h4, hxz, hyw⟩
    · rintro ⟨a1, a3, h2, h4, hxz, hyw⟩
      exact ⟨⟨hxz, hyw⟩, h2, h4, a1, a3⟩
  have hBiff : ((x ≠ z ∧ y ≠ w) ∧ (adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x)) ↔
      (Dd y z ∧ Dd w x ∧ Cl y z w x) := by
    unfold Cl
    constructor
    · rintro ⟨⟨hxz, hyw⟩, h1, h3, a2, a4⟩
      exact ⟨a2, a4, h3, h1, hyw, fun h => hxz h.symm⟩
    · rintro ⟨a2, a4, h3, h1, hyw, hzx⟩
      exact ⟨⟨fun h => hzx h.symm, hyw⟩, h1, h3, a2, a4⟩
  have hexcl : (x ≠ z ∧ y ≠ w) →
      (adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w) →
      (adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x) → False := by
    rintro ⟨hxz, hyw⟩ ⟨h2, h4, a1, a3⟩ ⟨h1, h3, a2, a4⟩
    exact (hq_first x y z w h1 h2 h3 h4 hxz hyw) ⟨a1, a2⟩
  by_cases hnd : x ≠ z ∧ y ≠ w
  · by_cases hA : adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w
    · by_cases hB : adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x
      · exact (hexcl hnd hA hB).elim
      · have hU1 := hAiff.1 ⟨hnd, hA⟩
        have hU2 : ¬ (Dd y z ∧ Dd w x ∧ Cl y z w x) := fun h => hB (hBiff.2 h).2
        rw [if_pos hnd, if_pos hA, if_pos hU1, if_neg hU2, add_zero]
    · by_cases hB : adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x
      · have hU1 : ¬ (Dd x y ∧ Dd z w ∧ Cl x y z w) := fun h => hA (hAiff.2 h).2
        have hU2 := hBiff.1 ⟨hnd, hB⟩
        rw [if_pos hnd, if_neg hA, if_pos hB, if_neg hU1, if_pos hU2, zero_add]
      · have hU1 : ¬ (Dd x y ∧ Dd z w ∧ Cl x y z w) := fun h => hA (hAiff.2 h).2
        have hU2 : ¬ (Dd y z ∧ Dd w x ∧ Cl y z w x) := fun h => hB (hBiff.2 h).2
        rw [if_pos hnd, if_neg hA, if_neg hB, if_neg hU1, if_neg hU2, add_zero]
  · have hU1 : ¬ (Dd x y ∧ Dd z w ∧ Cl x y z w) := fun h => hnd (hAiff.2 h).1
    have hU2 : ¬ (Dd y z ∧ Dd w x ∧ Cl y z w x) := fun h => hnd (hBiff.2 h).1
    rw [if_neg hnd, if_neg hU1, if_neg hU2, add_zero]

/-- **The H⁴ defect of one block.** -/
theorem trace_defect_block (hn : 2 ≤ n) (d : V n → ℂ) (cellAx : Nat → RealAxis3)
    (cax : RealAxis3) (θ : ℝ) :
    Matrix.trace ((blockDiag d - blockOp (modelBlock adj des (axisRot (blockAx cellAx) θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot (blockAx cellAx) θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot (blockAx cellAx) θ))) *
        (blockDiag d - blockOp (modelBlock adj des (axisRot (blockAx cellAx) θ)))) -
      Matrix.trace ((blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock adj des (constRot cax θ)))) =
      4 * pairSum cellAx θ n := by
  have hmain := trace_defect_H4_rotations adj des d (blockAx cellAx) cax θ
    adj_irrefl adj_symm des_adj des_asymm htri hq horient
  have h1 : ∑ x, ∑ y, ∑ z, ∑ w, blockU cellAx θ x y z w = 2 * pairSum cellAx θ n :=
    sum_closed_walks hn (blockVal cellAx θ) (blockU cellAx θ)
      (fun i j => -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (cellAx i.val) (cellAx j.val))))
      (fun _ _ _ _ => rfl)
      (fun i e j e' => by
        unfold blockVal
        rw [desAx_tr hn cellAx i e, desAx_tr hn cellAx j e'])
  rw [hmain]
  calc _ = ∑ x, ∑ w, ∑ z, ∑ y, (blockU cellAx θ x y z w + blockU cellAx θ y z w x) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ =>
          Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y _ =>
            split_term (blockVal cellAx θ) x y z w))))
    _ = ∑ x, ∑ w, ∑ z, ∑ y, blockU cellAx θ x y z w +
          ∑ x, ∑ w, ∑ z, ∑ y, blockU cellAx θ y z w x :=
        sum4_add (fun x y z w => blockU cellAx θ x y z w)
          (fun x y z w => blockU cellAx θ y z w x)
    _ = ∑ x, ∑ y, ∑ z, ∑ w, blockU cellAx θ x y z w +
          ∑ y, ∑ z, ∑ w, ∑ x, blockU cellAx θ y z w x := by
        rw [sum4_xwzy_to_xyzw (blockU cellAx θ), sum4_xwzy_to_yzwx (blockU cellAx θ)]
    _ = 4 * pairSum cellAx θ n := by
        rw [h1]
        ring

end SimplexBlock
end EvgenyTheorem
