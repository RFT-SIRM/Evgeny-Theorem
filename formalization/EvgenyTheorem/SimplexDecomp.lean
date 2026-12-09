import EvgenyTheorem.SimplexBlock

/-!
# Graphs glued from blocks: cycles of length at most 4 lie in one block

Section 2 of `docs/SG_SIMPLEX_H4_PROOF.md`, abstractly. A `Decomp n ι W` presents a graph on `W`
as a union of copies `φ b : V n → W` (`b : ι`) of the block of `SimplexBlock.lean`, subject to
Fact 1: two distinct blocks share at most one vertex, and a shared vertex is a corner of both.
(For `SG_d(m)` the blocks are the copies of `SG_d(1)` shifted by even vectors, and Fact 1 holds
because two shifts differ by `2 (e_i - e_k)`.)

From Fact 1 and the fact that two corners of a block are never adjacent, an edge lies in a single
block, and:

* `triangle_local`: a triangle lies in one block;
* `cycle4_local`: a non-degenerate 4-cycle lies in one block.

The argument: an edge whose block differs from the blocks of both neighbouring edges would have both
endpoints shared with other blocks, hence both corners, hence adjacent corners; and if two blocks
each contain two consecutive edges of a 4-cycle, they share two distinct vertices.

Consequently the three graph conditions used by `H4Rotations.lean` hold in the glued graph, with
`desW` the designated edges of the blocks: `htriW`, `hqW`, `horientW`. It depends only on the Lean
core library.
-/

namespace EvgenyTheorem
namespace SimplexBlock

variable {n : Nat} {ι W : Type}

/-- A corner of a block. -/
def isCorner : V n → Prop
  | .corner _ => True
  | .mid _ _ _ => False

/-- Two adjacent vertices of a block are never both corners. -/
theorem adj_not_corners {u v : V n} (h : adj u v) : ¬ (isCorner u ∧ isCorner v) := by
  rintro ⟨hu, hv⟩
  cases u <;> cases v <;> simp [isCorner, adj] at hu hv h

/-- A graph glued from copies of a block (Fact 1 of the proof): two distinct blocks share at most
one vertex, and a shared vertex is a corner of both. -/
structure Decomp (n : Nat) (ι W : Type) where
  φ : ι → V n → W
  inj : ∀ b u v, φ b u = φ b v → u = v
  share_corner : ∀ b b', b ≠ b' → ∀ u u', φ b u = φ b' u' → isCorner u ∧ isCorner u'
  share_unique : ∀ b b', b ≠ b' → ∀ u v u' v', φ b u = φ b' u' → φ b v = φ b' v' → u = v

namespace Decomp

variable (D : Decomp n ι W)

/-- Adjacency in the glued graph: an edge of some block. -/
def adjW (x y : W) : Prop := ∃ b u v, D.φ b u = x ∧ D.φ b v = y ∧ adj u v

/-- Designated edges of the glued graph: those of some block. -/
def desW (x y : W) : Prop := ∃ b u v, D.φ b u = x ∧ D.φ b v = y ∧ des u v

/-- An edge designated in some direction. -/
def DdW (x y : W) : Prop := D.desW x y ∨ D.desW y x

theorem adjW_symm {x y : W} (h : D.adjW x y) : D.adjW y x := by
  obtain ⟨b, u, v, hu, hv, a⟩ := h
  exact ⟨b, v, u, hv, hu, adj_symm _ _ a⟩

theorem adjW_irrefl (x : W) : ¬ D.adjW x x := by
  rintro ⟨b, u, v, hu, hv, a⟩
  have : u = v := D.inj b u v (hu.trans hv.symm)
  subst this
  exact adj_irrefl _ a

/-- An edge of a block lies in only one block. -/
theorem same_block_of_edge {b b' : ι} {u v u' v' : V n}
    (hu : D.φ b u = D.φ b' u') (hv : D.φ b v = D.φ b' v') (a : adj u v) : b = b' := by
  by_cases hne : b = b'
  · exact hne
  · exact (adj_not_corners a ⟨(D.share_corner b b' hne u u' hu).1,
      (D.share_corner b b' hne v v' hv).1⟩).elim

/-- A designated edge of the glued graph that is an edge `(u, v)` of the block `b` is designated
in `b`. -/
theorem des_of_desW {b : ι} {u v : V n} {x y : W} (hu : D.φ b u = x) (hv : D.φ b v = y)
    (a : adj u v) (h : D.desW x y) : des u v := by
  obtain ⟨b', u', v', hu', hv', hd⟩ := h
  have hb : b = b' := D.same_block_of_edge (hu.trans hu'.symm) (hv.trans hv'.symm) a
  subst hb
  have e1 : u = u' := D.inj b u u' (hu.trans hu'.symm)
  have e2 : v = v' := D.inj b v v' (hv.trans hv'.symm)
  subst e1
  subst e2
  exact hd

theorem desW_of_des {b : ι} {u v : V n} {x y : W} (hu : D.φ b u = x) (hv : D.φ b v = y)
    (h : des u v) : D.desW x y := ⟨b, u, v, hu, hv, h⟩

/-- On an edge of a block, `DdW` is `Dd`. -/
theorem DdW_iff {b : ι} {u v : V n} {x y : W} (hu : D.φ b u = x) (hv : D.φ b v = y)
    (a : adj u v) : D.DdW x y ↔ Dd u v := by
  constructor
  · rintro (h | h)
    · exact Or.inl (D.des_of_desW hu hv a h)
    · exact Or.inr (D.des_of_desW hv hu (adj_symm _ _ a) h)
  · rintro (h | h)
    · exact Or.inl (D.desW_of_des hu hv h)
    · exact Or.inr (D.desW_of_des hv hu h)

/-- A designated edge is an edge. -/
theorem adjW_of_desW {x y : W} (h : D.desW x y) : D.adjW x y := by
  obtain ⟨b, u, v, hu, hv, hd⟩ := h
  exact ⟨b, u, v, hu, hv, des_adj _ _ hd⟩

/-- No edge is designated in both directions. -/
theorem desW_asymm {x y : W} (h : D.desW x y) : ¬ D.desW y x := by
  intro h'
  obtain ⟨b, u, v, hu, hv, hd⟩ := h
  have a : adj u v := des_adj _ _ hd
  have h'' := D.des_of_desW hv hu (adj_symm _ _ a) h'
  exact des_asymm _ _ hd h''

/-- **Triangles lie in one block.** -/
theorem triangle_local {x y z : W} (h1 : D.adjW x y) (h2 : D.adjW y z) (h3 : D.adjW z x) :
    ∃ b u1 u2 u3, D.φ b u1 = x ∧ D.φ b u2 = y ∧ D.φ b u3 = z ∧
      adj u1 u2 ∧ adj u2 u3 ∧ adj u3 u1 := by
  obtain ⟨b1, p1, q1, hp1, hq1, a1⟩ := h1
  obtain ⟨b2, p2, q2, hp2, hq2, a2⟩ := h2
  obtain ⟨b3, p3, q3, hp3, hq3, a3⟩ := h3
  have jy : D.φ b1 q1 = D.φ b2 p2 := hq1.trans hp2.symm
  have jz : D.φ b2 q2 = D.φ b3 p3 := hq2.trans hp3.symm
  have jx : D.φ b3 q3 = D.φ b1 p1 := hq3.trans hp1.symm
  have s1 : b3 ≠ b1 → b1 ≠ b2 → False := fun n31 n12 =>
    adj_not_corners a1 ⟨(D.share_corner b3 b1 n31 q3 p1 jx).2, (D.share_corner b1 b2 n12 q1 p2 jy).1⟩
  have s2 : b1 ≠ b2 → b2 ≠ b3 → False := fun n12 n23 =>
    adj_not_corners a2 ⟨(D.share_corner b1 b2 n12 q1 p2 jy).2, (D.share_corner b2 b3 n23 q2 p3 jz).1⟩
  have s3 : b2 ≠ b3 → b3 ≠ b1 → False := fun n23 n31 =>
    adj_not_corners a3 ⟨(D.share_corner b2 b3 n23 q2 p3 jz).2, (D.share_corner b3 b1 n31 q3 p1 jx).1⟩
  by_cases e12 : b1 = b2
  · by_cases e23 : b2 = b3
    · subst e12
      subst e23
      have e1 : q1 = p2 := D.inj b1 q1 p2 jy
      have e2 : q2 = p3 := D.inj b1 q2 p3 jz
      have e3 : q3 = p1 := D.inj b1 q3 p1 jx
      refine ⟨b1, p1, q1, q2, hp1, hq1, hq2, a1, ?_, ?_⟩
      · rw [e1]; exact a2
      · rw [e2, ← e3]; exact a3
    · exact (s3 e23 (fun h => e23 (e12.symm.trans h.symm))).elim
  · by_cases e23 : b2 = b3
    · exact (s1 (fun h => e12 (h.symm.trans e23.symm)) e12).elim
    · exact (s2 e12 e23).elim

/-- **Non-degenerate 4-cycles lie in one block.** -/
theorem cycle4_local {x y z w : W} (hxz : x ≠ z) (hyw : y ≠ w)
    (h1 : D.adjW x y) (h2 : D.adjW y z) (h3 : D.adjW z w) (h4 : D.adjW w x) :
    ∃ b u1 u2 u3 u4, D.φ b u1 = x ∧ D.φ b u2 = y ∧ D.φ b u3 = z ∧ D.φ b u4 = w ∧
      adj u1 u2 ∧ adj u2 u3 ∧ adj u3 u4 ∧ adj u4 u1 := by
  obtain ⟨b1, p1, q1, hp1, hq1, a1⟩ := h1
  obtain ⟨b2, p2, q2, hp2, hq2, a2⟩ := h2
  obtain ⟨b3, p3, q3, hp3, hq3, a3⟩ := h3
  obtain ⟨b4, p4, q4, hp4, hq4, a4⟩ := h4
  have jy : D.φ b1 q1 = D.φ b2 p2 := hq1.trans hp2.symm
  have jz : D.φ b2 q2 = D.φ b3 p3 := hq2.trans hp3.symm
  have jw : D.φ b3 q3 = D.φ b4 p4 := hq3.trans hp4.symm
  have jx : D.φ b4 q4 = D.φ b1 p1 := hq4.trans hp1.symm
  have s1 : b4 ≠ b1 → b1 ≠ b2 → False := fun n41 n12 =>
    adj_not_corners a1 ⟨(D.share_corner b4 b1 n41 q4 p1 jx).2, (D.share_corner b1 b2 n12 q1 p2 jy).1⟩
  have s2 : b1 ≠ b2 → b2 ≠ b3 → False := fun n12 n23 =>
    adj_not_corners a2 ⟨(D.share_corner b1 b2 n12 q1 p2 jy).2, (D.share_corner b2 b3 n23 q2 p3 jz).1⟩
  have s3 : b2 ≠ b3 → b3 ≠ b4 → False := fun n23 n34 =>
    adj_not_corners a3 ⟨(D.share_corner b2 b3 n23 q2 p3 jz).2, (D.share_corner b3 b4 n34 q3 p4 jw).1⟩
  have s4 : b3 ≠ b4 → b4 ≠ b1 → False := fun n34 n41 =>
    adj_not_corners a4 ⟨(D.share_corner b3 b4 n34 q3 p4 jw).2, (D.share_corner b4 b1 n41 q4 p1 jx).1⟩
  by_cases e12 : b1 = b2
  · by_cases e23 : b2 = b3
    · by_cases e34 : b3 = b4
      · subst e12
        subst e23
        subst e34
        have e1 : q1 = p2 := D.inj b1 q1 p2 jy
        have e2 : q2 = p3 := D.inj b1 q2 p3 jz
        have e3 : q3 = p4 := D.inj b1 q3 p4 jw
        have e4 : q4 = p1 := D.inj b1 q4 p1 jx
        refine ⟨b1, p1, q1, q2, q3, hp1, hq1, hq2, hq3, a1, ?_, ?_, ?_⟩
        · rw [e1]; exact a2
        · rw [e2]; exact a3
        · rw [e3, ← e4]; exact a4
      · exact (s4 e34 (fun h => e34 (e23.symm.trans (e12.symm.trans h.symm)))).elim
    · by_cases e34 : b3 = b4
      · -- two blocks, each containing two consecutive edges: they share `x` and `z`
        have n13 : b1 ≠ b3 := fun h => e23 (e12.symm.trans h)
        have hz1 : D.φ b1 q2 = D.φ b3 p3 := by rw [e12]; exact jz
        have hx1 : D.φ b1 p1 = D.φ b3 q4 := by rw [e34]; exact jx.symm
        have e : q2 = p1 := D.share_unique b1 b3 n13 q2 p1 p3 q4 hz1 hx1
        have hxz' : x = z := by
          calc x = D.φ b1 p1 := hp1.symm
            _ = D.φ b1 q2 := by rw [e]
            _ = z := by rw [e12]; exact hq2
        exact (hxz hxz').elim
      · exact (s3 e23 e34).elim
  · by_cases e23 : b2 = b3
    · by_cases e34 : b3 = b4
      · exact (s1 (fun h => e12 (h.symm.trans (e34.symm.trans e23.symm))) e12).elim
      · by_cases e41 : b4 = b1
        · -- two blocks, each containing two consecutive edges: they share `y` and `w`
          have n21 : b2 ≠ b1 := fun h => e12 h.symm
          have hy2 : D.φ b2 p2 = D.φ b1 q1 := jy.symm
          have hw2 : D.φ b2 q3 = D.φ b1 p4 := by rw [e23, ← e41]; exact jw
          have e : p2 = q3 := D.share_unique b2 b1 n21 p2 q3 q1 p4 hy2 hw2
          have hyw' : y = w := by
            calc y = D.φ b2 p2 := hp2.symm
              _ = D.φ b2 q3 := by rw [e]
              _ = w := by rw [e23]; exact hq3
          exact (hyw hyw').elim
        · exact (s1 e41 e12).elim
    · exact (s2 e12 e23).elim

/-- The graph conditions of the H⁴ defect formula hold in the glued graph: triangles. -/
theorem htriW : ∀ x y z : W, D.adjW x y → D.adjW y z → D.adjW z x →
    ¬ ((D.DdW x y ∧ D.DdW y z) ∨ (D.DdW y z ∧ D.DdW z x) ∨ (D.DdW z x ∧ D.DdW x y)) := by
  intro x y z h1 h2 h3
  obtain ⟨b, u1, u2, u3, hu1, hu2, hu3, a1, a2, a3⟩ := D.triangle_local h1 h2 h3
  rw [D.DdW_iff hu1 hu2 a1, D.DdW_iff hu2 hu3 a2, D.DdW_iff hu3 hu1 a3]
  exact htri u1 u2 u3 a1 a2 a3

/-- No non-degenerate 4-walk of the glued graph has two consecutive designated edges. -/
theorem hqW : ∀ x y z w : W, D.adjW x y → D.adjW y z → D.adjW z w → D.adjW w x →
    x ≠ z → y ≠ w →
    ¬ (D.DdW x y ∧ D.DdW y z) ∧ ¬ (D.DdW y z ∧ D.DdW z w) ∧
    ¬ (D.DdW z w ∧ D.DdW w x) ∧ ¬ (D.DdW w x ∧ D.DdW x y) := by
  intro x y z w h1 h2 h3 h4 hxz hyw
  obtain ⟨b, u1, u2, u3, u4, hu1, hu2, hu3, hu4, a1, a2, a3, a4⟩ :=
    D.cycle4_local hxz hyw h1 h2 h3 h4
  have n13 : u1 ≠ u3 := fun h => hxz (by rw [← hu1, ← hu3, h])
  have n24 : u2 ≠ u4 := fun h => hyw (by rw [← hu2, ← hu4, h])
  rw [D.DdW_iff hu1 hu2 a1, D.DdW_iff hu2 hu3 a2, D.DdW_iff hu3 hu4 a3,
    D.DdW_iff hu4 hu1 a4]
  exact hq u1 u2 u3 u4 a1 a2 a3 a4 n13 n24

/-- Opposite designated edges of a non-degenerate 4-walk of the glued graph: one along, one
against their direction. -/
theorem horientW : ∀ x y z w : W, x ≠ z → y ≠ w → D.adjW x y → D.adjW y z → D.adjW z w →
    D.adjW w x → D.DdW x y → D.DdW z w →
    (D.desW x y ∧ D.desW w z) ∨ (D.desW y x ∧ D.desW z w) := by
  intro x y z w hxz hyw h1 h2 h3 h4 d1 d3
  obtain ⟨b, u1, u2, u3, u4, hu1, hu2, hu3, hu4, a1, a2, a3, a4⟩ :=
    D.cycle4_local hxz hyw h1 h2 h3 h4
  have n13 : u1 ≠ u3 := fun h => hxz (by rw [← hu1, ← hu3, h])
  have n24 : u2 ≠ u4 := fun h => hyw (by rw [← hu2, ← hu4, h])
  have e1 := (D.DdW_iff hu1 hu2 a1).1 d1
  have e3 := (D.DdW_iff hu3 hu4 a3).1 d3
  rcases horient u1 u2 u3 u4 n13 n24 a1 a2 a3 a4 e1 e3 with ⟨c1, c3⟩ | ⟨c1, c3⟩
  · exact Or.inl ⟨D.desW_of_des hu1 hu2 c1, D.desW_of_des hu4 hu3 c3⟩
  · exact Or.inr ⟨D.desW_of_des hu2 hu1 c1, D.desW_of_des hu3 hu4 c3⟩

end Decomp

end SimplexBlock
end EvgenyTheorem
