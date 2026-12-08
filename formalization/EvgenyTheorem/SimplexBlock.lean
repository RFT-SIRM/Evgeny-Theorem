/-!
# One level-one block of a Sierpiński simplex graph

Section 0 and Section 3 of `docs/SG_SIMPLEX_H4_PROOF.md`, for every number `n = d + 1` of cells.
The block has the corners `v_i` and the midpoints `m_ij` (`i < j`). Cell `i` is the clique on
`{v_i} ∪ {m_ij : j ≠ i}`, so `v_i ~ m_ij` and two midpoints are adjacent exactly when their
index pairs meet. The designated directed edges are `D_0 = (v_0, m_01)`, `D_1 = (m_01, v_1)` and
`D_i = (m_0i, m_1i)` for `i ≥ 2`.

This file proves the three graph conditions used by the H⁴ defect formulas of
`H4Rotations.lean` (their hypotheses `htri`, `hq`, `horient`), for every `n`:

* `htri`: no triangle has two designated edges;
* `hq`: no non-degenerate 4-walk has two consecutive designated edges;
* `horient`: if two opposite edges of a non-degenerate 4-walk are designated, one is traversed
  along its direction and the other against it.

It depends only on the Lean core library.
-/

namespace EvgenyTheorem
namespace SimplexBlock

/-- Vertices of one block: the corners `v_i` and the midpoints `m_ij`, `i < j`. -/
inductive V (n : Nat) where
  | corner (i : Fin n) : V n
  | mid (i j : Fin n) (h : i.val < j.val) : V n
  deriving DecidableEq

variable {n : Nat}

/-- Adjacency: `v_i ~ m_ij`, and midpoints are adjacent when their index pairs meet. -/
def adj : V n → V n → Prop
  | .corner _, .corner _ => False
  | .corner i, .mid a b _ => i = a ∨ i = b
  | .mid a b _, .corner i => i = a ∨ i = b
  | .mid a b _, .mid c d _ => ¬ (a = c ∧ b = d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d)

instance (x y : V n) : Decidable (adj x y) := by
  cases x <;> cases y <;> simp only [adj] <;> infer_instance

/-- Adjacency is symmetric. -/
theorem adj_symm : ∀ x y : V n, adj x y → adj y x := by
  intro x y h
  cases x <;> cases y <;> simp only [adj] at h ⊢ <;> omega

/-- Adjacency is irreflexive. -/
theorem adj_irrefl : ∀ x : V n, ¬ adj x x := by
  intro x h
  cases x <;> simp [adj] at h

/-- The designated directed edges `D_0 = (v_0, m_01)`, `D_1 = (m_01, v_1)`,
`D_i = (m_0i, m_1i)` for `i ≥ 2`. -/
def des : V n → V n → Prop
  | .corner i, .mid a b _ => i.val = 0 ∧ a.val = 0 ∧ b.val = 1
  | .mid a b _, .corner i => a.val = 0 ∧ b.val = 1 ∧ i.val = 1
  | .mid a b _, .mid c d _ => a.val = 0 ∧ c.val = 1 ∧ b = d ∧ 2 ≤ b.val
  | .corner _, .corner _ => False

instance (x y : V n) : Decidable (des x y) := by
  cases x <;> cases y <;> simp only [des] <;> infer_instance

/-- An edge is designated in one of its directions. -/
def Dd (x y : V n) : Prop := des x y ∨ des y x

/-- A designated edge is an edge. -/
theorem des_adj : ∀ x y : V n, des x y → adj x y := by
  intro x y h
  cases x <;> cases y <;> simp only [des, adj] at h ⊢ <;> omega

/-- No edge is designated in both directions. -/
theorem des_asymm : ∀ x y : V n, des x y → ¬ des y x := by
  intro x y h h'
  cases x <;> cases y <;> simp only [des] at h h' <;> omega

/-- No triangle has two designated edges. -/
theorem htri : ∀ x y z : V n, adj x y → adj y z → adj z x →
    ¬ ((Dd x y ∧ Dd y z) ∨ (Dd y z ∧ Dd z x) ∨ (Dd z x ∧ Dd x y)) := by
  intro x y z h1 h2 h3
  cases x <;> cases y <;> cases z <;>
    simp only [adj, Dd, des] at h1 h2 h3 ⊢ <;> omega

/-- First consecutive pair of a non-degenerate 4-walk. -/
theorem hq_first : ∀ x y z w : V n, adj x y → adj y z → adj z w → adj w x → x ≠ z → y ≠ w →
    ¬ (Dd x y ∧ Dd y z) := by
  intro x y z w h1 h2 h3 h4 hxz hyw
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp only [adj, Dd, des, ne_eq, V.corner.injEq, V.mid.injEq, reduceCtorEq,
      not_false_eq_true] at h1 h2 h3 h4 hxz hyw ⊢ <;> omega

/-- No non-degenerate 4-walk has two consecutive designated edges. -/
theorem hq : ∀ x y z w : V n, adj x y → adj y z → adj z w → adj w x → x ≠ z → y ≠ w →
    ¬ (Dd x y ∧ Dd y z) ∧ ¬ (Dd y z ∧ Dd z w) ∧ ¬ (Dd z w ∧ Dd w x) ∧ ¬ (Dd w x ∧ Dd x y) := by
  intro x y z w h1 h2 h3 h4 hxz hyw
  exact ⟨hq_first x y z w h1 h2 h3 h4 hxz hyw,
    hq_first y z w x h2 h3 h4 h1 hyw (fun h => hxz h.symm),
    hq_first z w x y h3 h4 h1 h2 (fun h => hxz h.symm) (fun h => hyw h.symm),
    hq_first w x y z h4 h1 h2 h3 (fun h => hyw h.symm) hxz⟩

/-- Two designated edges traversed both along their direction cannot be opposite edges of a
non-degenerate 4-cycle. -/
theorem no_both_forward : ∀ x y z w : V n, des x y → des z w → adj y z → adj w x →
    x ≠ z → y ≠ w → False := by
  intro x y z w a1 a3 h2 h4 hxz hyw
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp only [adj, des, ne_eq, V.corner.injEq, V.mid.injEq, reduceCtorEq,
      not_false_eq_true] at a1 a3 h2 h4 hxz hyw <;> omega

/-- Opposite designated edges of a non-degenerate 4-walk: one along, one against. -/
theorem horient : ∀ x y z w : V n, x ≠ z → y ≠ w → adj x y → adj y z → adj z w → adj w x →
    Dd x y → Dd z w → (des x y ∧ des w z) ∨ (des y x ∧ des z w) := by
  intro x y z w hxz hyw h1 h2 h3 h4 a1 a3
  rcases a1 with a1 | a1 <;> rcases a3 with a3 | a3
  · exact (no_both_forward x y z w a1 a3 h2 h4 hxz hyw).elim
  · exact Or.inl ⟨a1, a3⟩
  · exact Or.inr ⟨a1, a3⟩
  · exact (no_both_forward y x w z a1 a3 (adj_symm _ _ h4) (adj_symm _ _ h2)
      (fun h => hyw h) (fun h => hxz h)).elim

end SimplexBlock
end EvgenyTheorem
