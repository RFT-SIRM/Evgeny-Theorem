import EvgenyTheorem.SimplexArithmetic

/-!
# The count of pairs of cells equals `2 (N_diff - 1)`

`SimplexArithmetic.lean` states the defect of `SG_d(m)` with `pairCount n`, the number of ordered
pairs of cells with different axes other than `(0, 1)`, `(1, 0)`. The paper writes it with
`N_diff(d) = C(d+1, 2) - ∑_a C(n_a, 2)`, where `n_a = #{k ≤ d : k % 3 = a}`. This file proves
`pairCount (d + 1) = 2 * (N_diff d - 1)` (`pairCount_eq_two_mul_nDiff_sub_one`); substituting it into
`trace_defect_sg_xyz` gives the formula in the form of the paper.
-/

namespace EvgenyTheorem
namespace SimplexBlock

/-- The number of cells among the first `n` whose axis is `a` (`k % 3 = a`). -/
def resCount (n a : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin n => i.val % 3 = a)).card

/-- `N_diff(d) = C(d+1, 2) - ∑_a C(n_a, 2)`, the number of pairs of cells of a block with different
axes. -/
def nDiff (d : Nat) : Nat :=
  (d + 1).choose 2 - ∑ a ∈ Finset.range 3, (resCount (d + 1) a).choose 2

/-- The cells are split into the three axes. -/
theorem sum_resCount (n : Nat) : ∑ a ∈ Finset.range 3, resCount n a = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.range 3) (f := fun i : Fin n => i.val % 3)
    (fun i _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
  simpa [resCount] using h.symm

/-- The cardinality of a disjoint union. -/
theorem card_union_disjoint' {α : Type*} [DecidableEq α] (A B : Finset α) (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty] at this
  omega

/-- The number of ordered pairs of cells with equal axes. -/
def equalCount (n : Nat) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val % 3 = p.2.val % 3)).card

/-- The pairs with equal axes are the squares of the three classes. -/
theorem equalCount_eq (n : Nat) :
    equalCount n = ∑ a ∈ Finset.range 3, resCount n a * resCount n a := by
  unfold equalCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => p.1.val % 3)
    (t := Finset.range 3) (fun p _ => Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have e : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val % 3 = p.2.val % 3)).filter
        (fun p => p.1.val % 3 = a) =
      (Finset.univ.filter (fun i : Fin n => i.val % 3 = a)) ×ˢ
        (Finset.univ.filter (fun i : Fin n => i.val % 3 = a)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
  show ((Finset.univ.filter (fun p : Fin n × Fin n => p.1.val % 3 = p.2.val % 3)).filter
      (fun p => p.1.val % 3 = a)).card = resCount n a * resCount n a
  rw [e, Finset.card_product]
  try rfl

/-- The pairs with different axes. -/
def differCount (n : Nat) : Nat :=
  (Finset.univ.filter (fun p : Fin n × Fin n => ¬ (p.1.val % 3 = p.2.val % 3))).card

/-- Equal and different pairs make up all `n * n` pairs. -/
theorem differ_add_equal (n : Nat) : differCount n + equalCount n = n * n := by
  unfold differCount equalCount
  have h : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val % 3 = p.2.val % 3)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n => ¬ (p.1.val % 3 = p.2.val % 3))).card =
      (Finset.univ : Finset (Fin n × Fin n)).card := by
    first
      | exact Finset.filter_card_add_filter_neg_card_eq_card _
      | exact Finset.card_filter_add_card_filter_not _
      | (rw [← card_union_disjoint' _ _
            (Finset.disjoint_filter_filter_neg _ _ _), Finset.filter_union_filter_neg_eq])
  rw [add_comm]
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h

/-- Removing the two pairs `(0, 1)` and `(1, 0)` from the pairs with different axes. -/
theorem pairCount_add_two {n : Nat} (hn : 2 ≤ n) : pairCount n + 2 = differCount n := by
  unfold pairCount differCount
  have hne : ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ≠
      ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
    intro h
    have := congrArg (fun p : Fin n × Fin n => p.1.val) h
    simp at this
  have hset : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ (p.1.val % 3 = p.2.val % 3))) =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1.val % 3 ≠ p.2.val % 3 ∧
          ¬ ((p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0)))) ∪
      {((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)),
        ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
    omega
  have hdis : Disjoint
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1.val % 3 ≠ p.2.val % 3 ∧
          ¬ ((p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0))))
      {((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)),
        ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))} := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at h2
    omega
  rw [hset, card_union_disjoint' _ _ hdis, Finset.card_pair hne]
  omega

/-- `2 * C(k, 2) + k = k * k`. -/
theorem two_mul_choose_two (k : Nat) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_succ k 1
    simp only [Nat.choose_one_right] at h
    rw [show (k + 1).choose 2 = k + k.choose 2 from h]
    nlinarith [ih]

/-- **The count of pairs is `2 (N_diff - 1)`.** -/
theorem pairCount_eq_two_mul_nDiff_sub_one (d : Nat) (hd : 1 ≤ d) :
    pairCount (d + 1) = 2 * (nDiff d - 1) := by
  have h1 := sum_resCount (d + 1)
  have h2 := equalCount_eq (d + 1)
  have h3 := differ_add_equal (d + 1)
  have h4 := pairCount_add_two (show 2 ≤ d + 1 by omega)
  have c := two_mul_choose_two (d + 1)
  have c0 := two_mul_choose_two (resCount (d + 1) 0)
  have c1 := two_mul_choose_two (resCount (d + 1) 1)
  have c2 := two_mul_choose_two (resCount (d + 1) 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 h2
  unfold nDiff
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

end SimplexBlock
end EvgenyTheorem
