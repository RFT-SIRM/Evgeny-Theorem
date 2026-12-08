import EvgenyTheorem.SimplexBlock

/-!
# The cells of a block and the closing table

Section 3 of `docs/SG_SIMPLEX_H4_PROOF.md`, the combinatorial part of the count. Cell `i` of a block
(`n = d + 1 ≥ 2` cells) has the designated edge `D_i` from `srcV i` to `tgtV i`, and `tr i e` are its
two traversals (`e = false`: along the direction, `e = true`: against it).

* `Dd_iff`, `tr_injective`: the traversals of the cells are exactly the edges designated in some
  direction, and different `(i, e)` give different traversals;
* `cellIdx_src_tgt`: the cell of the designated edge of cell `i` is `i`;
* `closes_iff`: two traversals `(x, y) = tr i e`, `(z, w) = tr j e'` close a non-degenerate 4-walk
  `x → y → z → w → x` (that is, `y ~ z`, `w ~ x`, `x ≠ z`, `y ≠ w`) if and only if `i ≠ j`,
  `{i, j} ≠ {0, 1}` and `e ≠ e'`.

So every ordered pair of cells `i ≠ j`, `{i, j} ≠ {0, 1}`, is closed by exactly two of the four pairs
`(e, e')`. It depends only on the Lean core library.
-/

namespace EvgenyTheorem
namespace SimplexBlock

variable {n : Nat}

/-- The source of the designated edge of cell `i`. -/
def srcV (hn : 2 ≤ n) (i : Fin n) : V n :=
  if h0 : i.val = 0 then .corner i
  else if h1 : i.val = 1 then .mid ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  else .mid ⟨0, by omega⟩ i (by show 0 < i.val; omega)

/-- The target of the designated edge of cell `i`. -/
def tgtV (hn : 2 ≤ n) (i : Fin n) : V n :=
  if h0 : i.val = 0 then .mid ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  else if h1 : i.val = 1 then .corner i
  else .mid ⟨1, by omega⟩ i (by show 1 < i.val; omega)

/-- The two traversals of the designated edge of cell `i`. -/
def tr (hn : 2 ≤ n) (i : Fin n) (e : Bool) : V n × V n :=
  if e then (tgtV hn i, srcV hn i) else (srcV hn i, tgtV hn i)

/-- A non-degenerate closing of a 4-walk `x → y → z → w → x`. -/
def Cl (x y z w : V n) : Prop := adj y z ∧ adj w x ∧ x ≠ z ∧ y ≠ w

theorem closes_iff (hn : 2 ≤ n) (i j : Fin n) (e e' : Bool) :
    Cl (tr hn i e).1 (tr hn i e).2 (tr hn j e').1 (tr hn j e').2 ↔
      (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) ∧ e ≠ e') := by
  by_cases i0 : i.val = 0 <;> by_cases i1 : i.val = 1 <;> by_cases j0 : j.val = 0 <;>
    by_cases j1 : j.val = 1 <;> cases e <;> cases e' <;>
    simp [Cl, tr, srcV, tgtV, adj, i0, i1, j0, j1, Fin.ext_iff] <;> omega

/-- The cell of a designated edge: `D_0` in cell `0`, `D_1` in cell `1`, `D_i` in cell `i`. -/
def cellIdx : V n → V n → Nat
  | .corner _, .mid _ _ _ => 0
  | .mid _ _ _, .corner _ => 1
  | .mid _ b _, .mid _ _ _ => b.val
  | .corner _, .corner _ => 0

/-- The designated edge of cell `i` goes from `srcV i` to `tgtV i`. -/
theorem des_src_tgt (hn : 2 ≤ n) (i : Fin n) : des (srcV hn i) (tgtV hn i) := by
  by_cases i0 : i.val = 0 <;> by_cases i1 : i.val = 1 <;>
    simp [srcV, tgtV, des, i0, i1] <;> omega

/-- The cell of the designated edge of cell `i` is `i`. -/
theorem cellIdx_src_tgt (hn : 2 ≤ n) (i : Fin n) : cellIdx (srcV hn i) (tgtV hn i) = i.val := by
  by_cases i0 : i.val = 0 <;> by_cases i1 : i.val = 1 <;>
    simp [srcV, tgtV, cellIdx, i0, i1]

/-- Every designated edge is the designated edge of a cell. -/
theorem des_iff (hn : 2 ≤ n) (x y : V n) :
    des x y ↔ ∃ i : Fin n, srcV hn i = x ∧ tgtV hn i = y := by
  constructor
  · intro h
    cases x with
    | corner i0 =>
      cases y with
      | corner _ => simp [des] at h
      | mid a b hab =>
        simp only [des] at h
        refine ⟨i0, ?_, ?_⟩ <;> simp [srcV, tgtV, h.1, Fin.ext_iff] <;> omega
    | mid a b hab =>
      cases y with
      | corner i1 =>
        simp only [des] at h
        refine ⟨i1, ?_, ?_⟩ <;> simp [srcV, tgtV, h.2.2, Fin.ext_iff] <;> omega
      | mid c d hcd =>
        simp only [des] at h
        refine ⟨b, ?_, ?_⟩ <;>
          simp [srcV, tgtV, Fin.ext_iff, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega] <;>
          omega
  · rintro ⟨i, rfl, rfl⟩
    exact des_src_tgt hn i

/-- An edge is designated in some direction iff it is a traversal of the edge of a cell. -/
theorem Dd_iff (hn : 2 ≤ n) (x y : V n) :
    Dd x y ↔ ∃ (i : Fin n) (e : Bool), tr hn i e = (x, y) := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, rfl, rfl⟩ := (des_iff hn x y).1 h
      exact ⟨i, false, by simp [tr]⟩
    · obtain ⟨i, rfl, rfl⟩ := (des_iff hn y x).1 h
      exact ⟨i, true, by simp [tr]⟩
  · rintro ⟨i, e, h⟩
    cases e
    · simp only [tr, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl (des_src_tgt hn i)
    · simp only [tr, if_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (des_src_tgt hn i)

/-- The traversals of different (cell, direction) pairs are different. -/
theorem tr_injective (hn : 2 ≤ n) (i j : Fin n) (e e' : Bool)
    (h : tr hn i e = tr hn j e') : i = j ∧ e = e' := by
  by_cases i0 : i.val = 0 <;> by_cases i1 : i.val = 1 <;> by_cases j0 : j.val = 0 <;>
    by_cases j1 : j.val = 1 <;> cases e <;> cases e' <;>
    simp [tr, srcV, tgtV, i0, i1, j0, j1, Fin.ext_iff] at h ⊢ <;> omega

end SimplexBlock
end EvgenyTheorem
