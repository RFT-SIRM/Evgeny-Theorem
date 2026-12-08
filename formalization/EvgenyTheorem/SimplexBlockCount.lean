import EvgenyTheorem.SimplexBlockCells
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Counting the closed 4-walks of a block

Section 3 of `docs/SG_SIMPLEX_H4_PROOF.md`, the factor 8. The vertex type of a block is finite, and
a sum over closed non-degenerate 4-walks `x → y → z → w → x` whose first and third edges are
designated collapses to a sum over the cells: by `closes_iff`, each ordered pair of cells `i ≠ j`
with `{i, j} ≠ {0, 1}` is closed by exactly two of the four pairs of traversals.

* `sum_closed_walks`: for a summand which on traversals of the cells `i`, `j` equals `f i j`,
  `∑_{x,y,z,w} [Dd x y ∧ Dd z w ∧ Cl x y z w] U x y z w
     = 2 ∑_{i ≠ j, {i,j} ≠ {0,1}} f i j`.
-/

namespace EvgenyTheorem
namespace SimplexBlock

variable {n : Nat}

/-- The vertex type of a block is a sum of two finite types. -/
def equivSum : V n ≃ Fin n ⊕ {p : Fin n × Fin n // p.1.val < p.2.val} where
  toFun x := match x with
    | .corner i => Sum.inl i
    | .mid i j h => Sum.inr ⟨(i, j), h⟩
  invFun s := match s with
    | Sum.inl i => .corner i
    | Sum.inr ⟨(i, j), h⟩ => .mid i j h
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with i | ⟨⟨i, j⟩, h⟩ <;> rfl

instance : Fintype (V n) :=
  Fintype.ofEquiv (Fin n ⊕ {p : Fin n × Fin n // p.1.val < p.2.val}) equivSum.symm

instance (x y : V n) : Decidable (Dd x y) :=
  inferInstanceAs (Decidable (des x y ∨ des y x))

instance (x y z w : V n) : Decidable (Cl x y z w) :=
  inferInstanceAs (Decidable (adj y z ∧ adj w x ∧ x ≠ z ∧ y ≠ w))

section SumLemmas

variable {α : Type*} [Fintype α]

/-- Reorder four nested sums: `(x, w, z, y) ↦ (x, y, z, w)`. -/
theorem sum4_xwzy_to_xyzw (T : α → α → α → α → ℂ) :
    ∑ x, ∑ w, ∑ z, ∑ y, T x y z w = ∑ x, ∑ y, ∑ z, ∑ w, T x y z w := by
  calc ∑ x, ∑ w, ∑ z, ∑ y, T x y z w
      = ∑ x, ∑ w, ∑ y, ∑ z, T x y z w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => Finset.sum_comm))
    _ = ∑ x, ∑ y, ∑ w, ∑ z, T x y z w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x, ∑ y, ∑ z, ∑ w, T x y z w :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => Finset.sum_comm))

/-- Reverse the order of four nested sums: `(x, w, z, y) ↦ (y, z, w, x)`. -/
theorem sum4_xwzy_to_yzwx (T : α → α → α → α → ℂ) :
    ∑ x, ∑ w, ∑ z, ∑ y, T y z w x = ∑ y, ∑ z, ∑ w, ∑ x, T y z w x := by
  calc ∑ x, ∑ w, ∑ z, ∑ y, T y z w x
      = ∑ x, ∑ w, ∑ y, ∑ z, T y z w x :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun w _ => Finset.sum_comm))
    _ = ∑ x, ∑ y, ∑ w, ∑ z, T y z w x :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ y, ∑ x, ∑ w, ∑ z, T y z w x := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ z, ∑ w, T y z w x :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
    _ = ∑ y, ∑ z, ∑ x, ∑ w, T y z w x :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ y, ∑ z, ∑ w, ∑ x, T y z w x :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))

end SumLemmas

/-- A traversal of a cell is a designated edge. -/
theorem Dd_tr (hn : 2 ≤ n) (i : Fin n) (e : Bool) : Dd (tr hn i e).1 (tr hn i e).2 :=
  (Dd_iff hn _ _).2 ⟨i, e, rfl⟩

/-- The pair of vertices of the traversal `(i, e)`. -/
def trPair (hn : 2 ≤ n) (a : Fin n × Bool) : V n × V n := tr hn a.1 a.2

/-- A sum over the designated edges is the sum over the cells and the two directions. -/
theorem sum_collapse_Dd (hn : 2 ≤ n) (K : V n → V n → ℂ) (hK : ∀ x y, ¬ Dd x y → K x y = 0) :
    ∑ x, ∑ y, K x y = ∑ i : Fin n, ∑ e : Bool, K (tr hn i e).1 (tr hn i e).2 := by
  have hinj : ∀ a b : Fin n × Bool, trPair hn a = trPair hn b → a = b := by
    intro a b h
    obtain ⟨h1, h2⟩ := tr_injective hn a.1 b.1 a.2 b.2 h
    exact Prod.ext h1 h2
  have hsub : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)).image (trPair hn), K p.1 p.2 =
      ∑ p : V n × V n, K p.1 p.2 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    apply hK
    intro hd
    obtain ⟨i, e, h⟩ := (Dd_iff hn p.1 p.2).1 hd
    exact hp (Finset.mem_image.2 ⟨(i, e), Finset.mem_univ _, by simpa [trPair] using h⟩)
  have e1 : ∑ x, ∑ y, K x y = ∑ p : V n × V n, K p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : V n × V n => K p.1 p.2)).symm
  have e2 : ∑ i : Fin n, ∑ e : Bool, K (tr hn i e).1 (tr hn i e).2 =
      ∑ a : Fin n × Bool, K (trPair hn a).1 (trPair hn a).2 :=
    (Fintype.sum_prod_type (fun a : Fin n × Bool => K (trPair hn a).1 (trPair hn a).2)).symm
  calc ∑ x, ∑ y, K x y = ∑ p : V n × V n, K p.1 p.2 := e1
    _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)).image (trPair hn), K p.1 p.2 := hsub.symm
    _ = ∑ a : Fin n × Bool, K (trPair hn a).1 (trPair hn a).2 :=
        Finset.sum_image (fun a _ b _ h => hinj a b h)
    _ = ∑ i : Fin n, ∑ e : Bool, K (tr hn i e).1 (tr hn i e).2 := e2.symm

/-- Sum over `e, e'` of an indicator of `e ≠ e'`. -/
theorem sum_bool_ne (c : Prop) [Decidable c] (v : ℂ) :
    (∑ e : Bool, ∑ e' : Bool, (if c ∧ e ≠ e' then v else 0)) = 2 * (if c then v else 0) := by
  by_cases hc : c <;> simp [hc, Fintype.sum_bool] <;> ring

/-- **The count of closed 4-walks of a block.** -/
theorem sum_closed_walks (hn : 2 ≤ n) (val U : V n → V n → V n → V n → ℂ)
    (f : Fin n → Fin n → ℂ)
    (hU : ∀ x y z w, U x y z w = if Dd x y ∧ Dd z w ∧ Cl x y z w then val x y z w else 0)
    (hval : ∀ i e j e', val (tr hn i e).1 (tr hn i e).2 (tr hn j e').1 (tr hn j e').2 = f i j) :
    ∑ x, ∑ y, ∑ z, ∑ w, U x y z w =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) then f i j else 0) := by
  have hz : ∀ x y z w : V n, ¬ Dd z w → U x y z w = 0 := by
    intro x y z w hzw
    rw [hU]
    simp [hzw]
  have hy : ∀ x y z w : V n, ¬ Dd x y → U x y z w = 0 := by
    intro x y z w hxy
    rw [hU]
    simp [hxy]
  have step3 : ∀ (i : Fin n) (e : Bool) (j : Fin n) (e' : Bool),
      U (tr hn i e).1 (tr hn i e).2 (tr hn j e').1 (tr hn j e').2 =
        if (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∧ e ≠ e'
        then f i j else 0 := by
    intro i e j e'
    rw [hU, hval]
    have hd1 := Dd_tr hn i e
    have hd2 := Dd_tr hn j e'
    have hiff : (Dd (tr hn i e).1 (tr hn i e).2 ∧ Dd (tr hn j e').1 (tr hn j e').2 ∧
        Cl (tr hn i e).1 (tr hn i e).2 (tr hn j e').1 (tr hn j e').2) ↔
        ((i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∧ e ≠ e') := by
      constructor
      · intro h
        have r := (closes_iff hn i j e e').1 h.2.2
        exact ⟨⟨r.1, r.2.1⟩, r.2.2⟩
      · intro h
        exact ⟨hd1, hd2, (closes_iff hn i j e e').2 ⟨h.1.1, h.1.2, h.2⟩⟩
    exact if_congr hiff rfl rfl
  have h1 : ∀ x y : V n, ∑ z, ∑ w, U x y z w =
      ∑ j : Fin n, ∑ e' : Bool, U x y (tr hn j e').1 (tr hn j e').2 :=
    fun x y => sum_collapse_Dd hn (fun z w => U x y z w) (fun z w hzw => hz x y z w hzw)
  calc ∑ x, ∑ y, ∑ z, ∑ w, U x y z w
      = ∑ x, ∑ y, ∑ j : Fin n, ∑ e' : Bool, U x y (tr hn j e').1 (tr hn j e').2 :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y))
    _ = ∑ i : Fin n, ∑ e : Bool, ∑ j : Fin n, ∑ e' : Bool,
          U (tr hn i e).1 (tr hn i e).2 (tr hn j e').1 (tr hn j e').2 :=
        sum_collapse_Dd hn
          (fun x y => ∑ j : Fin n, ∑ e' : Bool, U x y (tr hn j e').1 (tr hn j e').2)
          (fun x y hxy => Finset.sum_eq_zero (fun j _ =>
            Finset.sum_eq_zero (fun e' _ => hy x y _ _ hxy)))
    _ = ∑ i : Fin n, ∑ e : Bool, ∑ j : Fin n, ∑ e' : Bool,
          (if (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∧ e ≠ e'
            then f i j else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun e _ =>
          Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun e' _ => step3 i e j e'))))
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ e : Bool, ∑ e' : Bool,
          (if (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))) ∧ e ≠ e'
            then f i j else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ j : Fin n,
          2 * (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
            then f i j else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sum_bool_ne _ _))
    _ = 2 * ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
            then f i j else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]

end SimplexBlock
end EvgenyTheorem
