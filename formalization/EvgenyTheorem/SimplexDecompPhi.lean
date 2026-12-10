import EvgenyTheorem.SimplexDecomp

/-!
# Vertices of one block inside a glued graph

Pure logic for `SimplexDecomp.lean`: for two vertices `φ b u`, `φ b v` of the block `b` of a glued
graph, adjacency, designated edges and inequality in the glued graph are exactly those of the block
(`adjW_phi`, `desW_phi`, `DdW_phi`, `φ_ne_iff`). The reason is Fact 1: an edge of another block
between two vertices of `b` would join two shared vertices, which are corners, and corners are
never adjacent. It depends only on the Lean core library.
-/

namespace EvgenyTheorem
namespace SimplexBlock

namespace Decomp

variable {n : Nat} {ι W : Type} (D : Decomp n ι W)

/-- Adjacency of two vertices of a block, seen in the glued graph. -/
theorem adjW_phi {b : ι} {u v : V n} : D.adjW (D.φ b u) (D.φ b v) ↔ adj u v := by
  constructor
  · rintro ⟨b', u', v', hu', hv', a'⟩
    by_cases hbb : b' = b
    · subst hbb
      have e1 : u' = u := D.inj b' u' u hu'
      have e2 : v' = v := D.inj b' v' v hv'
      subst e1
      subst e2
      exact a'
    · exact (adj_not_corners a' ⟨(D.share_corner b' b hbb u' u hu').1,
        (D.share_corner b' b hbb v' v hv').1⟩).elim
  · intro a
    exact ⟨b, u, v, rfl, rfl, a⟩

/-- A designated edge of the glued graph between two vertices of a block is designated in it. -/
theorem desW_phi {b : ι} {u v : V n} : D.desW (D.φ b u) (D.φ b v) ↔ des u v := by
  constructor
  · rintro ⟨b', u', v', hu', hv', d'⟩
    have a' : adj u' v' := des_adj _ _ d'
    by_cases hbb : b' = b
    · subst hbb
      have e1 : u' = u := D.inj b' u' u hu'
      have e2 : v' = v := D.inj b' v' v hv'
      subst e1
      subst e2
      exact d'
    · exact (adj_not_corners a' ⟨(D.share_corner b' b hbb u' u hu').1,
        (D.share_corner b' b hbb v' v hv').1⟩).elim
  · intro d
    exact ⟨b, u, v, rfl, rfl, d⟩

/-- An edge designated in some direction, between two vertices of a block. -/
theorem DdW_phi {b : ι} {u v : V n} : D.DdW (D.φ b u) (D.φ b v) ↔ Dd u v := by
  unfold DdW Dd
  rw [D.desW_phi, D.desW_phi]

/-- The embedding of a block is injective on inequalities. -/
theorem φ_ne_iff {b : ι} {u v : V n} : D.φ b u ≠ D.φ b v ↔ u ≠ v := by
  constructor
  · intro h huv
    exact h (by rw [huv])
  · intro h huv
    exact h (D.inj b u v huv)

/-- A designated edge in some direction is an edge. -/
theorem adjW_of_DdW {x y : W} (h : D.DdW x y) : D.adjW x y := by
  rcases h with h | h
  · exact D.adjW_of_desW h
  · exact D.adjW_symm (D.adjW_of_desW h)

end Decomp

end SimplexBlock
end EvgenyTheorem
