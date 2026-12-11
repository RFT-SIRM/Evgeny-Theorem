import EvgenyTheorem.SimplexDecomp

/-!
# `SG_d(m)` in coordinates is a graph glued from blocks

Section 0 and Fact 1 of `docs/SG_SIMPLEX_H4_PROOF.md`. `SG_d(m)` is built in integer barycentric
coordinates (`src/graph/sg_simplex_graph.py`): `V_m = ⋃_i (V_{m-1} + 2^{m-1} e_i)`. Its level-one
blocks are copies of `SG_d(1)`, shifted by `2 Q(w)` where `Q(w) = ∑ₜ 2ᵗ e_{wₜ}` and the address
`w = (w₀, …, w_{m-2})` runs over `Fin (m - 1) → Fin (d + 1)` (the block number is
`∑ₜ wₜ (d+1)ᵗ`). Inside a block the corner `v_i` is `2 e_i` and the midpoint `m_ij` is `e_i + e_j`.

* `posFn_injective`: the address is determined by `Q(w)`;
* `parity_cases`: two offsets of a block with equal parities are two corners or equal;
* `phiC_share_corner`, `phiC_share_unique`: **Fact 1** — a vertex shared by two different blocks is
  a corner of both, and two different blocks share at most one vertex. The reason: the shifts are
  even, so parity forces the shared vertex to be a corner, and then `Q(w) - Q(w') = e_{i'} - e_i`
  determines the corner;
* `concreteDecomp`: the resulting `Decomp` of `SimplexDecomp.lean`, with vertex type `Fin n → ℕ`.

It depends only on the Lean core library.
-/

namespace EvgenyTheorem
namespace SimplexBlock

variable {n : Nat}

/-- The indicator vector of the coordinate `i`. -/
def ind (i k : Fin n) : Nat := if k = i then 1 else 0

/-- Half of the shift of the block with address `w`: `∑ₜ 2ᵗ e_{wₜ}` (least significant digit first). -/
def posFn : (K : Nat) → (Fin K → Fin n) → Fin n → Nat
  | 0, _ => fun _ => 0
  | K + 1, w => fun k => ind (w 0) k + 2 * posFn K (fun i => w i.succ) k

/-- The address determines the position. -/
theorem posFn_injective : ∀ (K : Nat) (w w' : Fin K → Fin n), posFn K w = posFn K w' → w = w'
  | 0, w, w', _ => funext (fun i => i.elim0)
  | K + 1, w, w', h => by
    have hk : ∀ k, ind (w 0) k + 2 * posFn K (fun i => w i.succ) k =
        ind (w' 0) k + 2 * posFn K (fun i => w' i.succ) k := fun k => congrFun h k
    have h0 : w 0 = w' 0 := by
      have := hk (w 0)
      by_cases e : w 0 = w' 0
      · exact e
      · simp only [ind, if_true, if_neg e] at this
        omega
    have ht : posFn K (fun i => w i.succ) = posFn K (fun i => w' i.succ) := by
      funext k
      have := hk k
      rw [h0] at this
      omega
    have ht' := posFn_injective K _ _ ht
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht' j

/-- The indicator vector takes the value `1` at `i` and `0` elsewhere. -/
theorem ind_cases (i k : Fin n) : (k = i ∧ ind i k = 1) ∨ (k ≠ i ∧ ind i k = 0) := by
  unfold ind
  by_cases h : k = i
  · exact Or.inl ⟨h, by simp [h]⟩
  · exact Or.inr ⟨h, by simp [h]⟩

/-- The offset of a vertex inside its block: the corner `v_i` is `2 e_i`, the midpoint `m_ij` is
`e_i + e_j`. -/
def vecOf : V n → Fin n → Nat
  | .corner i => fun k => 2 * ind i k
  | .mid i j _ => fun k => ind i k + ind j k

/-- The coordinates of the vertex `u` of the block with address `w`: the shift `2 Q(w)` plus the
offset. -/
def phiC (K : Nat) (w : Fin K → Fin n) (u : V n) : Fin n → Nat :=
  fun k => 2 * posFn K w k + vecOf u k

/-- Offsets of vertices have equal parity vectors only for two corners or equal vertices. -/
theorem parity_cases {u u' : V n} (h : ∀ k, vecOf u k % 2 = vecOf u' k % 2) :
    (isCorner u ∧ isCorner u') ∨ u = u' := by
  cases u with
  | corner i =>
    cases u' with
    | corner j => exact Or.inl ⟨trivial, trivial⟩
    | mid c d hcd =>
      exfalso
      have h1 := h c
      simp only [vecOf] at h1
      have f1 := ind_cases c c
      have f2 := ind_cases d c
      omega
  | mid a b hab =>
    cases u' with
    | corner j =>
      exfalso
      have h1 := h a
      simp only [vecOf] at h1
      have f1 := ind_cases a a
      have f2 := ind_cases b a
      omega
    | mid c d hcd =>
      right
      have h1 := h a
      have h3 := h c
      simp only [vecOf] at h1 h3
      have f1 := ind_cases a a
      have f2 := ind_cases b a
      have f3 := ind_cases c a
      have f4 := ind_cases d a
      have f5 := ind_cases a c
      have f6 := ind_cases b c
      have f7 := ind_cases c c
      have f8 := ind_cases d c
      have hac : a = c := by omega
      subst hac
      have h2 := h b
      simp only [vecOf] at h2
      have g1 := ind_cases a b
      have g2 := ind_cases b b
      have g3 := ind_cases d b
      have hbd : b = d := by omega
      subst hbd
      rfl

/-- A corner is some `corner i`. -/
theorem corner_of_isCorner {u : V n} (h : isCorner u) : ∃ i, u = .corner i := by
  cases u with
  | corner i => exact ⟨i, rfl⟩
  | mid a b hab => exact False.elim h

/-- The coordinates determine the vertex inside a block. -/
theorem phiC_inj (K : Nat) (w : Fin K → Fin n) {u v : V n} (h : phiC K w u = phiC K w v) :
    u = v := by
  have hv : ∀ k, vecOf u k % 2 = vecOf v k % 2 := fun k => by
    have := congrFun h k
    simp only [phiC] at this
    omega
  rcases parity_cases hv with ⟨hu, hv'⟩ | e
  · obtain ⟨i, rfl⟩ := corner_of_isCorner hu
    obtain ⟨j, rfl⟩ := corner_of_isCorner hv'
    have h1 := congrFun h i
    simp only [phiC, vecOf] at h1
    have f1 := ind_cases i i
    have f2 := ind_cases j i
    have hij : i = j := by omega
    subst hij
    rfl
  · exact e

/-- **Fact 1, first half.** A vertex shared by two different blocks is a corner of both. -/
theorem phiC_share_corner {K : Nat} {w w' : Fin K → Fin n} (hw : w ≠ w') {u u' : V n}
    (h : phiC K w u = phiC K w' u') : isCorner u ∧ isCorner u' := by
  have hp : ∀ k, vecOf u k % 2 = vecOf u' k % 2 := fun k => by
    have := congrFun h k
    simp only [phiC] at this
    omega
  rcases parity_cases hp with hc | e
  · exact hc
  · subst e
    cases u with
    | corner i => exact ⟨trivial, trivial⟩
    | mid a b hab =>
      exfalso
      apply hw
      apply posFn_injective K
      funext k
      have := congrFun h k
      simp only [phiC] at this
      omega

/-- **Fact 1, second half.** Two different blocks share at most one vertex. -/
theorem phiC_share_unique {K : Nat} {w w' : Fin K → Fin n} (hw : w ≠ w') {u v u' v' : V n}
    (hu : phiC K w u = phiC K w' u') (hv : phiC K w v = phiC K w' v') : u = v := by
  obtain ⟨cu, cu'⟩ := phiC_share_corner hw hu
  obtain ⟨cv, cv'⟩ := phiC_share_corner hw hv
  obtain ⟨i, rfl⟩ := corner_of_isCorner cu
  obtain ⟨i', rfl⟩ := corner_of_isCorner cu'
  obtain ⟨j, rfl⟩ := corner_of_isCorner cv
  obtain ⟨j', rfl⟩ := corner_of_isCorner cv'
  by_cases hii : i = i'
  · subst hii
    exfalso
    apply hw
    apply posFn_injective K
    funext k
    have := congrFun hu k
    simp only [phiC, vecOf] at this
    omega
  · have a1 := congrFun hu i
    have a2 := congrFun hv i
    simp only [phiC, vecOf] at a1 a2
    have f1 := ind_cases i i
    have f2 := ind_cases i' i
    have f3 := ind_cases j i
    have f4 := ind_cases j' i
    have hij : i = j := by omega
    subst hij
    rfl

/-- **The graph `SG_d(m)` as a graph glued from blocks.** The blocks are indexed by the addresses
`w : Fin K → Fin n` (`K = m - 1`), the vertices are points of `ℕⁿ`, and the block `w` is the block
of `SimplexBlock.lean` shifted by `2 Q(w)`. -/
def concreteDecomp (n K : Nat) : Decomp n (Fin K → Fin n) (Fin n → Nat) where
  φ := phiC K
  inj := fun w _ _ h => phiC_inj K w h
  share_corner := fun _ _ hne _ _ h => phiC_share_corner hne h
  share_unique := fun _ _ hne _ _ _ _ h1 h2 => phiC_share_unique hne h1 h2

end SimplexBlock
end EvgenyTheorem
