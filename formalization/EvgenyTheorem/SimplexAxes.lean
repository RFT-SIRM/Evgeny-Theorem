import EvgenyTheorem.SimplexGlobal

/-!
# The axis function exists

`trace_defect_glued` and `trace_defect_sg` take an axis function `ax` on pairs of vertices together
with the hypothesis `hax`: on a designated edge of the block `b` it is the axis `axB b` of its cell.
This file shows that such a function exists, so the theorems are not vacuous. A designated edge
`(φ b u, φ b v)` determines `b`, `u` and `v` (an edge lies in one block), hence its axis.
-/

namespace EvgenyTheorem
namespace SimplexBlock

namespace Decomp

variable {n : Nat} {ι W : Type} (D : Decomp n ι W)

/-- For any axes of the cells of the blocks there is an axis function of the glued graph. -/
theorem exists_ax (axB : ι → Nat → RealAxis3) (cax : RealAxis3) :
    ∃ ax : W → W → RealAxis3,
      ∀ b u v, des u v → ax (D.φ b u) (D.φ b v) = blockAx (axB b) u v := by
  classical
  refine ⟨fun x y =>
    if h : ∃ p : ι × V n × V n, des p.2.1 p.2.2 ∧ D.φ p.1 p.2.1 = x ∧ D.φ p.1 p.2.2 = y then
      blockAx (axB (Classical.choose h).1) (Classical.choose h).2.1 (Classical.choose h).2.2
    else cax, ?_⟩
  intro b u v hd
  have h : ∃ p : ι × V n × V n, des p.2.1 p.2.2 ∧ D.φ p.1 p.2.1 = D.φ b u ∧
      D.φ p.1 p.2.2 = D.φ b v := ⟨(b, u, v), hd, rfl, rfl⟩
  have hs := Classical.choose_spec h
  dsimp only
  rw [dif_pos h]
  generalize Classical.choose h = p at hs ⊢
  obtain ⟨b', u', v'⟩ := p
  obtain ⟨hd', hu', hv'⟩ := hs
  have hb : b' = b := D.same_block_of_edge hu' hv' (des_adj _ _ hd')
  subst hb
  have e1 : u' = u := D.inj b' u' u hu'
  have e2 : v' = v := D.inj b' v' v hv'
  subst e1
  subst e2
  rfl

end Decomp

open Matrix in
/-- **The H⁴ defect of `SG_d(m)`, with an axis function that exists.** -/
theorem trace_defect_sg_exists {n K : Nat} (hn : 2 ≤ n) (d : SGV n K → ℂ)
    (axB : (Fin K → Fin n) → Nat → RealAxis3) (cax : RealAxis3) (θ : ℝ) :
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
        4 * ∑ b : Fin K → Fin n, pairSum (axB b) θ n := by
  obtain ⟨ax, hax⟩ := (sgDecomp n K).exists_ax axB cax
  exact ⟨ax, trace_defect_sg hn d axB ax hax cax θ⟩

end SimplexBlock
end EvgenyTheorem
