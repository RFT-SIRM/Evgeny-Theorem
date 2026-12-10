import EvgenyTheorem.SimplexDecompPhi
import EvgenyTheorem.SimplexDecompSum
import EvgenyTheorem.SimplexBlockDefect

/-!
# The H⁴ defect of a graph glued from blocks

Section 2 of `docs/SG_SIMPLEX_H4_PROOF.md`, assembled. Let `D : Decomp n ι W` be a graph glued from
the blocks of `SimplexBlock.lean`, with the designated edges of the blocks, the rotation about the
axis `axB b i` on the edge of the cell `i` of the block `b`, and the control with one fixed axis.
Then (`trace_defect_glued`)

  `Tr H⁴ - Tr H_C⁴ = 4 ∑_b pairSum (axB b)`,

where `pairSum` is the sum over the ordered pairs `i ≠ j`, `{i, j} ≠ {0, 1}` of cells of one block
of `-2 sin²(θ/2) (1 - n_i · n_j)`.

The proof applies `trace_defect_H4_rotations` to the glued graph (its three graph conditions are
`htriW`, `hqW`, `horientW`), writes the resulting sum over closed 4-walks as a sum over the blocks
(`sum_over_blocks`), identifies the summand on each block with the summand of the single-block case
(`globalTerm_phi`), and uses the single-block count (`block_walk_sum`).
-/

namespace EvgenyTheorem
namespace SimplexBlock

open Matrix

variable {n : Nat}

/-- The summand of the closed-walk sum for one block. -/
noncomputable def blockTerm (cellAx : Nat → RealAxis3) (θ : ℝ) (x y z w : V n) : ℂ :=
  if x ≠ z ∧ y ≠ w then
    (if adj y z ∧ adj w x ∧ IsDesEdge des x y ∧ IsDesEdge des z w then
      blockVal cellAx θ x y z w
    else if adj x y ∧ adj z w ∧ IsDesEdge des y z ∧ IsDesEdge des w x then
      blockVal cellAx θ y z w x
    else 0)
  else 0

/-- **The sum over the closed 4-walks of one block.** -/
theorem block_walk_sum (hn : 2 ≤ n) (cellAx : Nat → RealAxis3) (θ : ℝ) :
    ∑ x : V n, ∑ y : V n, ∑ z : V n, ∑ w : V n, blockTerm cellAx θ x y z w =
      4 * pairSum cellAx θ n := by
  have h1 : ∑ x, ∑ y, ∑ z, ∑ w, blockU cellAx θ x y z w = 2 * pairSum cellAx θ n :=
    sum_closed_walks hn (blockVal cellAx θ) (blockU cellAx θ)
      (fun i j => -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (cellAx i.val) (cellAx j.val))))
      (fun _ _ _ _ => rfl)
      (fun i e j e' => by
        unfold blockVal
        rw [desAx_tr hn cellAx i e, desAx_tr hn cellAx j e'])
  calc ∑ x : V n, ∑ y : V n, ∑ z : V n, ∑ w : V n, blockTerm cellAx θ x y z w
      = ∑ x, ∑ w, ∑ z, ∑ y, blockTerm cellAx θ x y z w :=
        (sum4_xwzy_to_xyzw (blockTerm cellAx θ)).symm
    _ = ∑ x, ∑ w, ∑ z, ∑ y, (blockU cellAx θ x y z w + blockU cellAx θ y z w x) :=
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

namespace Decomp

variable {ι W : Type} [Fintype ι] [Fintype W] [DecidableEq W] (D : Decomp n ι W)

noncomputable instance : DecidableRel D.adjW := fun x y => Classical.propDecidable _

noncomputable instance : DecidableRel D.desW := fun x y => Classical.propDecidable _

/-- The summand of the closed-walk sum of the glued graph, for the axis function `ax`. -/
noncomputable def globalTerm (ax : W → W → RealAxis3) (θ : ℝ) (x y z w : W) : ℂ :=
  if x ≠ z ∧ y ≠ w then
    (if D.adjW y z ∧ D.adjW w x ∧ IsDesEdge D.desW x y ∧ IsDesEdge D.desW z w then
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (desAx D.desW ax x y) (desAx D.desW ax z w)))
    else if D.adjW x y ∧ D.adjW z w ∧ IsDesEdge D.desW y z ∧ IsDesEdge D.desW w x then
      -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (desAx D.desW ax y z) (desAx D.desW ax w x)))
    else 0)
  else 0

/-- A non-zero summand belongs to a non-degenerate closed 4-walk. -/
theorem globalTerm_support (ax : W → W → RealAxis3) (θ : ℝ) {x y z w : W}
    (h : D.globalTerm ax θ x y z w ≠ 0) :
    x ≠ z ∧ y ≠ w ∧ D.adjW x y ∧ D.adjW y z ∧ D.adjW z w ∧ D.adjW w x := by
  unfold globalTerm at h
  by_cases hnd : x ≠ z ∧ y ≠ w
  · rw [if_pos hnd] at h
    by_cases hA : D.adjW y z ∧ D.adjW w x ∧ IsDesEdge D.desW x y ∧ IsDesEdge D.desW z w
    · obtain ⟨h2, h4, a1, a3⟩ := hA
      exact ⟨hnd.1, hnd.2, D.adjW_of_DdW a1, h2, D.adjW_of_DdW a3, h4⟩
    · rw [if_neg hA] at h
      by_cases hB : D.adjW x y ∧ D.adjW z w ∧ IsDesEdge D.desW y z ∧ IsDesEdge D.desW w x
      · obtain ⟨h1, h3, a2, a4⟩ := hB
        exact ⟨hnd.1, hnd.2, h1, D.adjW_of_DdW a2, h3, D.adjW_of_DdW a4⟩
      · rw [if_neg hB] at h
        exact (h rfl).elim
  · rw [if_neg hnd] at h
    exact (h rfl).elim

/-- The axis of a designated edge of a block, seen in the glued graph. -/
theorem desAx_phi (axB : ι → Nat → RealAxis3) (ax : W → W → RealAxis3)
    (hax : ∀ b u v, des u v → ax (D.φ b u) (D.φ b v) = blockAx (axB b) u v)
    (b : ι) {u v : V n} (h : IsDesEdge des u v) :
    desAx D.desW ax (D.φ b u) (D.φ b v) = desAx des (blockAx (axB b)) u v := by
  unfold desAx
  by_cases hd : des u v
  · rw [if_pos ((D.desW_phi (b := b) (u := u) (v := v)).2 hd), if_pos hd]
    exact hax b u v hd
  · have hdv : des v u := Or.resolve_left h hd
    have hnW : ¬ D.desW (D.φ b u) (D.φ b v) :=
      fun hh => hd ((D.desW_phi (b := b) (u := u) (v := v)).1 hh)
    rw [if_neg hnW, if_neg hd]
    exact hax b v u hdv

/-- The value of a pair of designated edges is the same in the glued graph and in the block. -/
theorem value_phi (axB : ι → Nat → RealAxis3) (ax : W → W → RealAxis3) (θ : ℝ)
    (hax : ∀ b u v, des u v → ax (D.φ b u) (D.φ b v) = blockAx (axB b) u v)
    (b : ι) {a1 a2 a3 a4 : V n} (h12 : IsDesEdge des a1 a2) (h34 : IsDesEdge des a3 a4) :
    -2 * (Complex.ofReal (Real.sin (θ / 2))) ^ 2 *
        (1 - Complex.ofReal (axisDot (desAx D.desW ax (D.φ b a1) (D.φ b a2))
          (desAx D.desW ax (D.φ b a3) (D.φ b a4)))) =
      blockVal (axB b) θ a1 a2 a3 a4 := by
  unfold blockVal
  rw [D.desAx_phi axB ax hax b h12, D.desAx_phi axB ax hax b h34]

/-- On the walks of one block the summand of the glued graph is the summand of the block. -/
theorem globalTerm_phi (axB : ι → Nat → RealAxis3) (ax : W → W → RealAxis3) (θ : ℝ)
    (hax : ∀ b u v, des u v → ax (D.φ b u) (D.φ b v) = blockAx (axB b) u v)
    (b : ι) (u1 u2 u3 u4 : V n) :
    D.globalTerm ax θ (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4) =
      blockTerm (axB b) θ u1 u2 u3 u4 := by
  unfold globalTerm blockTerm
  have hnd : (D.φ b u1 ≠ D.φ b u3 ∧ D.φ b u2 ≠ D.φ b u4) ↔ (u1 ≠ u3 ∧ u2 ≠ u4) := by
    rw [D.φ_ne_iff, D.φ_ne_iff]
  have hAiff : (D.adjW (D.φ b u2) (D.φ b u3) ∧ D.adjW (D.φ b u4) (D.φ b u1) ∧
        IsDesEdge D.desW (D.φ b u1) (D.φ b u2) ∧ IsDesEdge D.desW (D.φ b u3) (D.φ b u4)) ↔
      (adj u2 u3 ∧ adj u4 u1 ∧ IsDesEdge des u1 u2 ∧ IsDesEdge des u3 u4) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(D.adjW_phi (b := b) (u := u2) (v := u3)).1 h1,
        (D.adjW_phi (b := b) (u := u4) (v := u1)).1 h2,
        (D.DdW_phi (b := b) (u := u1) (v := u2)).1 h3,
        (D.DdW_phi (b := b) (u := u3) (v := u4)).1 h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(D.adjW_phi (b := b) (u := u2) (v := u3)).2 h1,
        (D.adjW_phi (b := b) (u := u4) (v := u1)).2 h2,
        (D.DdW_phi (b := b) (u := u1) (v := u2)).2 h3,
        (D.DdW_phi (b := b) (u := u3) (v := u4)).2 h4⟩
  have hBiff : (D.adjW (D.φ b u1) (D.φ b u2) ∧ D.adjW (D.φ b u3) (D.φ b u4) ∧
        IsDesEdge D.desW (D.φ b u2) (D.φ b u3) ∧ IsDesEdge D.desW (D.φ b u4) (D.φ b u1)) ↔
      (adj u1 u2 ∧ adj u3 u4 ∧ IsDesEdge des u2 u3 ∧ IsDesEdge des u4 u1) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(D.adjW_phi (b := b) (u := u1) (v := u2)).1 h1,
        (D.adjW_phi (b := b) (u := u3) (v := u4)).1 h2,
        (D.DdW_phi (b := b) (u := u2) (v := u3)).1 h3,
        (D.DdW_phi (b := b) (u := u4) (v := u1)).1 h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(D.adjW_phi (b := b) (u := u1) (v := u2)).2 h1,
        (D.adjW_phi (b := b) (u := u3) (v := u4)).2 h2,
        (D.DdW_phi (b := b) (u := u2) (v := u3)).2 h3,
        (D.DdW_phi (b := b) (u := u4) (v := u1)).2 h4⟩
  by_cases hnd' : u1 ≠ u3 ∧ u2 ≠ u4
  · have hndW := hnd.2 hnd'
    rw [if_pos hndW, if_pos hnd']
    by_cases hA : adj u2 u3 ∧ adj u4 u1 ∧ IsDesEdge des u1 u2 ∧ IsDesEdge des u3 u4
    · rw [if_pos (hAiff.2 hA), if_pos hA]
      exact D.value_phi axB ax θ hax b hA.2.2.1 hA.2.2.2
    · rw [if_neg (mt hAiff.1 hA), if_neg hA]
      by_cases hB : adj u1 u2 ∧ adj u3 u4 ∧ IsDesEdge des u2 u3 ∧ IsDesEdge des u4 u1
      · rw [if_pos (hBiff.2 hB), if_pos hB]
        exact D.value_phi axB ax θ hax b hB.2.2.1 hB.2.2.2
      · rw [if_neg (mt hBiff.1 hB), if_neg hB]
  · rw [if_neg (mt hnd.1 hnd'), if_neg hnd']

/-- **The H⁴ defect of a graph glued from blocks.** -/
theorem trace_defect_glued (hn : 2 ≤ n) (d : W → ℂ) (axB : ι → Nat → RealAxis3)
    (ax : W → W → RealAxis3)
    (hax : ∀ b u v, des u v → ax (D.φ b u) (D.φ b v) = blockAx (axB b) u v)
    (cax : RealAxis3) (θ : ℝ) :
    Matrix.trace ((blockDiag d - blockOp (modelBlock D.adjW D.desW (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (axisRot ax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (axisRot ax θ)))) -
      Matrix.trace ((blockDiag d - blockOp (modelBlock D.adjW D.desW (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (constRot cax θ))) *
        (blockDiag d - blockOp (modelBlock D.adjW D.desW (constRot cax θ)))) =
      4 * ∑ b : ι, pairSum (axB b) θ n := by
  have hmain := trace_defect_H4_rotations D.adjW D.desW d ax cax θ
    (fun x => D.adjW_irrefl x) (fun x y h => D.adjW_symm h) (fun x y h => D.adjW_of_desW h)
    (fun x y h => D.desW_asymm h) D.htriW D.hqW D.horientW
  rw [hmain]
  have hF : ∀ x y z w, D.globalTerm ax θ x y z w ≠ 0 →
      x ≠ z ∧ y ≠ w ∧ D.adjW x y ∧ D.adjW y z ∧ D.adjW z w ∧ D.adjW w x :=
    fun x y z w h => D.globalTerm_support ax θ h
  calc _ = ∑ x, ∑ w, ∑ z, ∑ y, D.globalTerm ax θ x y z w := rfl
    _ = ∑ x, ∑ y, ∑ z, ∑ w, D.globalTerm ax θ x y z w :=
        sum4_xwzy_to_xyzw (D.globalTerm ax θ)
    _ = ∑ b : ι, ∑ u1 : V n, ∑ u2 : V n, ∑ u3 : V n, ∑ u4 : V n,
          D.globalTerm ax θ (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4) :=
        D.sum_over_blocks (D.globalTerm ax θ) hF
    _ = ∑ b : ι, ∑ u1 : V n, ∑ u2 : V n, ∑ u3 : V n, ∑ u4 : V n,
          blockTerm (axB b) θ u1 u2 u3 u4 :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun u1 _ =>
          Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun u3 _ =>
            Finset.sum_congr rfl (fun u4 _ =>
              D.globalTerm_phi axB ax θ hax b u1 u2 u3 u4)))))
    _ = ∑ b : ι, 4 * pairSum (axB b) θ n :=
        Finset.sum_congr rfl (fun b _ => block_walk_sum hn (axB b) θ)
    _ = 4 * ∑ b : ι, pairSum (axB b) θ n := by
        rw [Finset.mul_sum]

end Decomp

end SimplexBlock
end EvgenyTheorem
