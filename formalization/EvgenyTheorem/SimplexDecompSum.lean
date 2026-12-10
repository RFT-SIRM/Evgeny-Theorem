import EvgenyTheorem.SimplexDecomp
import EvgenyTheorem.SimplexBlockCount
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Sums over the closed 4-walks of a graph glued from blocks

Section 2 of `docs/SG_SIMPLEX_H4_PROOF.md`, the bookkeeping. Let `D : Decomp n ι W` be a graph glued
from blocks (`SimplexDecomp.lean`). A function `F` of four vertices that vanishes unless its
arguments form a non-degenerate 4-walk is supported on the walks of single blocks, and each such
walk lies in exactly one block (two blocks share at most one vertex). Hence

  `∑_{x,y,z,w ∈ W} F x y z w = ∑_{b} ∑_{u₁,u₂,u₃,u₄ ∈ V n} F (φ_b u₁) (φ_b u₂) (φ_b u₃) (φ_b u₄)`.

This is `sum_over_blocks`. It rests on a general counting lemma, `sum_fibers`: a sum over `P` equals
the sum over `A` of the values at the images, when every point with a non-zero value has exactly
one preimage.
-/

namespace EvgenyTheorem
namespace SimplexBlock

section Fibers

variable {P A : Type*} [Fintype P] [Fintype A] [DecidableEq P]

/-- If every point of `P` with a non-zero value has exactly one preimage under `Φ`, then the sum of
`F` over `P` is the sum over `A` of `F ∘ Φ`. -/
theorem sum_fibers (F : P → ℂ) (Φ : A → P)
    (hsupp : ∀ p, F p ≠ 0 → ∃ a, Φ a = p)
    (huniq : ∀ a a', Φ a = Φ a' → F (Φ a) ≠ 0 → a = a') :
    ∑ p, F p = ∑ a, F (Φ a) := by
  have h : ∀ p, F p = ∑ a, (if Φ a = p then F p else 0) := by
    intro p
    by_cases hp : F p = 0
    · rw [hp]
      first
        | (symm
           apply Finset.sum_eq_zero
           intro a _
           exact ite_self _)
        | simp
    · obtain ⟨a0, ha0⟩ := hsupp p hp
      have h0 : ∀ a ∈ (Finset.univ : Finset A), a ≠ a0 →
          (if Φ a = p then F p else 0) = 0 := by
        intro a _ hne
        have hne' : Φ a ≠ p := fun h' =>
          hne (huniq a a0 (h'.trans ha0.symm) (by rw [h']; exact hp))
        exact if_neg hne'
      have h1 : a0 ∉ (Finset.univ : Finset A) → (if Φ a0 = p then F p else 0) = 0 :=
        fun hh => absurd (Finset.mem_univ a0) hh
      rw [Finset.sum_eq_single a0 h0 h1, if_pos ha0]
  calc ∑ p, F p = ∑ p, ∑ a, (if Φ a = p then F p else 0) :=
        Finset.sum_congr rfl (fun p _ => h p)
    _ = ∑ a, ∑ p, (if Φ a = p then F p else 0) := Finset.sum_comm
    _ = ∑ a, F (Φ a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        first
          | (rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)])
          | simp

end Fibers

section Reindex

variable {α : Type*} [Fintype α]

/-- Four nested sums as a sum over the fourfold product. -/
theorem sum4_eq_prod (G : α → α → α → α → ℂ) :
    ∑ x, ∑ y, ∑ z, ∑ w, G x y z w = ∑ p : α × α × α × α, G p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  first
    | (rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl (fun x _ => ?_)
       rw [Fintype.sum_prod_type]
       refine Finset.sum_congr rfl (fun y _ => ?_)
       rw [Fintype.sum_prod_type])
    | simp only [Fintype.sum_prod_type]

end Reindex

namespace Decomp

variable {n : Nat} {ι W : Type} [Fintype ι] [Fintype W] [DecidableEq W] (D : Decomp n ι W)

/-- The map from the walks of the blocks to the walks of the glued graph. -/
def quadMap (a : ι × (V n × V n × V n × V n)) : W × W × W × W :=
  (D.φ a.1 a.2.1, D.φ a.1 a.2.2.1, D.φ a.1 a.2.2.2.1, D.φ a.1 a.2.2.2.2)

/-- **A sum over the closed 4-walks of the glued graph is the sum over the blocks.** -/
theorem sum_over_blocks (F : W → W → W → W → ℂ)
    (hF : ∀ x y z w, F x y z w ≠ 0 →
      x ≠ z ∧ y ≠ w ∧ D.adjW x y ∧ D.adjW y z ∧ D.adjW z w ∧ D.adjW w x) :
    ∑ x, ∑ y, ∑ z, ∑ w, F x y z w =
      ∑ b : ι, ∑ u1 : V n, ∑ u2 : V n, ∑ u3 : V n, ∑ u4 : V n,
        F (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4) := by
  have hsupp : ∀ p : W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0 → ∃ a, D.quadMap a = p := by
    rintro ⟨x, y, z, w⟩ hne
    obtain ⟨hxz, hyw, h1, h2, h3, h4⟩ := hF x y z w hne
    obtain ⟨b, u1, u2, u3, u4, e1, e2, e3, e4, -, -, -, -⟩ :=
      D.cycle4_local hxz hyw h1 h2 h3 h4
    refine ⟨(b, u1, u2, u3, u4), ?_⟩
    show (D.φ b u1, D.φ b u2, D.φ b u3, D.φ b u4) = (x, y, z, w)
    rw [e1, e2, e3, e4]
  have huniq : ∀ a a' : ι × (V n × V n × V n × V n), D.quadMap a = D.quadMap a' →
      F (D.quadMap a).1 (D.quadMap a).2.1 (D.quadMap a).2.2.1 (D.quadMap a).2.2.2 ≠ 0 →
      a = a' := by
    rintro ⟨b, u1, u2, u3, u4⟩ ⟨b', u1', u2', u3', u4'⟩ hΦ hne
    have hΦ' : (D.φ b u1, D.φ b u2, D.φ b u3, D.φ b u4) =
        (D.φ b' u1', D.φ b' u2', D.φ b' u3', D.φ b' u4') := hΦ
    simp only [Prod.mk.injEq] at hΦ'
    obtain ⟨h1, h2, h3, h4⟩ := hΦ'
    have hne' : F (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4) ≠ 0 := hne
    obtain ⟨hxz, hyw, -, -, -, -⟩ := hF _ _ _ _ hne'
    have hb : b = b' := by
      by_cases hbb : b = b'
      · exact hbb
      · exfalso
        have hu : u1 = u3 := D.share_unique b b' hbb u1 u3 u1' u3' h1 h3
        exact hxz (by rw [hu])
    subst hb
    obtain rfl := D.inj b u1 u1' h1
    obtain rfl := D.inj b u2 u2' h2
    obtain rfl := D.inj b u3 u3' h3
    obtain rfl := D.inj b u4 u4' h4
    rfl
  have key := sum_fibers (fun p : W × W × W × W => F p.1 p.2.1 p.2.2.1 p.2.2.2) D.quadMap
    hsupp huniq
  calc ∑ x, ∑ y, ∑ z, ∑ w, F x y z w
      = ∑ p : W × W × W × W, F p.1 p.2.1 p.2.2.1 p.2.2.2 := sum4_eq_prod F
    _ = ∑ a : ι × (V n × V n × V n × V n),
          F (D.quadMap a).1 (D.quadMap a).2.1 (D.quadMap a).2.2.1 (D.quadMap a).2.2.2 := key
    _ = ∑ b : ι, ∑ q : V n × V n × V n × V n,
          F (D.quadMap (b, q)).1 (D.quadMap (b, q)).2.1 (D.quadMap (b, q)).2.2.1
            (D.quadMap (b, q)).2.2.2 := Fintype.sum_prod_type _
    _ = ∑ b : ι, ∑ u1 : V n, ∑ u2 : V n, ∑ u3 : V n, ∑ u4 : V n,
          F (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4) :=
        Finset.sum_congr rfl (fun b _ =>
          (sum4_eq_prod (fun u1 u2 u3 u4 => F (D.φ b u1) (D.φ b u2) (D.φ b u3) (D.φ b u4))).symm)

end Decomp

end SimplexBlock
end EvgenyTheorem
