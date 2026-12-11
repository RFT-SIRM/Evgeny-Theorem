import EvgenyTheorem.SimplexCoords
import EvgenyTheorem.SimplexDecompDefect

/-!
# The H⁴ defect of `SG_d(m)`

`SimplexCoords.lean` presents `SG_d(m)` (`n = d + 1`, `K = m - 1`) as a graph glued from blocks, but
with the infinite vertex type `Fin n → ℕ`. Here the vertex type is restricted to the points that
occur, which is finite, and `trace_defect_glued` is applied:

  `Tr H⁴ - Tr H_C⁴ = 4 ∑_w pairSum (axB w)`,

the sum over the block addresses `w : Fin K → Fin n`, for any axes `axB w i` of the cells.
-/

namespace EvgenyTheorem
namespace SimplexBlock

/-- The vertices of `SG_d(m)`: the points of `ℕⁿ` that are coordinates of a vertex of a block. -/
abbrev SGV (n K : Nat) : Type :=
  ↥(Set.range (fun a : (Fin K → Fin n) × V n => phiC K a.1 a.2))

variable {n K : Nat}

instance : Finite (SGV n K) := (Set.finite_range _).to_subtype

noncomputable instance : Fintype (SGV n K) := Fintype.ofFinite _

noncomputable instance : DecidableEq (SGV n K) := Classical.decEq _

/-- `SG_d(m)` as a graph glued from blocks, on the finite vertex type `SGV n K`. -/
def sgDecomp (n K : Nat) : Decomp n (Fin K → Fin n) (SGV n K) where
  φ := fun b u => ⟨phiC K b u, ⟨(b, u), rfl⟩⟩
  inj := fun b _ _ h => phiC_inj K b (congrArg Subtype.val h)
  share_corner := fun _ _ hne _ _ h => phiC_share_corner hne (congrArg Subtype.val h)
  share_unique := fun _ _ hne _ _ _ _ h1 h2 =>
    phiC_share_unique hne (congrArg Subtype.val h1) (congrArg Subtype.val h2)

open Matrix in
/-- **The H⁴ defect of `SG_d(m)`.** -/
theorem trace_defect_sg (hn : 2 ≤ n) (d : SGV n K → ℂ)
    (axB : (Fin K → Fin n) → Nat → RealAxis3) (ax : SGV n K → SGV n K → RealAxis3)
    (hax : ∀ b u v, des u v →
      ax ((sgDecomp n K).φ b u) ((sgDecomp n K).φ b v) = blockAx (axB b) u v)
    (cax : RealAxis3) (θ : ℝ) :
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
      4 * ∑ b : Fin K → Fin n, pairSum (axB b) θ n :=
  (sgDecomp n K).trace_defect_glued hn d axB ax hax cax θ

end SimplexBlock
end EvgenyTheorem
