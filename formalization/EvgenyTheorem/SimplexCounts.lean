/-!
# Counts of the Sierpinski simplex graph `SG_d(m)`

The graph `SG_d(m)` consists of `(d+1)^m` elementary simplices (cells). Each cell is a
complete graph on `d+1` vertices, so it has `d(d+1)/2` edges, and distinct cells share
no edge. A cell vertex is either one of the `d+1` corners of the whole simplex (it lies
in exactly one cell) or an interior gluing point (it lies in exactly two cells).

This module proves the closed forms for the numbers of cells, edges and vertices from
those incidence facts, with the dimension `d` as a parameter. It depends only on the
Lean core library.
-/

namespace EvgenyTheorem
namespace Simplex

/-- Number of elementary simplices at level `m`. -/
def cellCount (d m : Nat) : Nat := (d + 1) ^ m

/-- Number of edges of one elementary simplex: `d(d+1)/2`. -/
def edgesPerCell (d : Nat) : Nat := d * (d + 1) / 2

theorem two_mul_edgesPerCell (d : Nat) : 2 * edgesPerCell d = d * (d + 1) := by
  unfold edgesPerCell
  have h : d * (d + 1) % 2 = 0 := by
    induction d with
    | zero => rfl
    | succ k ih =>
      have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm 2 (k+1)]
        omega
      omega
  omega

/-- Number of edges at level `m`: every edge belongs to exactly one cell. -/
def edgeCount (d m : Nat) : Nat := edgesPerCell d * cellCount d m

/-- Closed form for the edge count: `2 |E| = d (d+1) (d+1)^m`. -/
theorem two_mul_edgeCount (d m : Nat) :
    2 * edgeCount d m = d * (d + 1) * (d + 1) ^ m := by
  unfold edgeCount cellCount
  rw [← Nat.mul_assoc, two_mul_edgesPerCell]

/-- Incidence count: if `c` cells contain `(d+1) * c` vertex slots in total, `d + 1`
corner vertices lie in one cell and the `k` remaining vertices lie in two cells each,
then `2 (d+1+k) = (d+1) c + (d+1)`. -/
theorem two_mul_vertexCount_of_incidence (d c k : Nat)
    (h : (d + 1) + 2 * k = (d + 1) * c) :
    2 * ((d + 1) + k) = (d + 1) * c + (d + 1) := by
  omega

/-- The number of vertices of `SG_d(m)`, defined by double counting. -/
def vertexCount (d m : Nat) : Nat := ((d + 1) * cellCount d m + (d + 1)) / 2

theorem two_mul_vertexCount_of_dvd (d m : Nat)
    (h : 2 ∣ (d + 1) * cellCount d m + (d + 1)) :
    2 * vertexCount d m = (d + 1) ^ (m + 1) + (d + 1) := by
  unfold vertexCount
  rw [Nat.mul_div_cancel' h]
  unfold cellCount
  rw [Nat.pow_succ, Nat.mul_comm ((d + 1) ^ m) (d + 1)]

/-- Level `m + 1` is `d + 1` copies of level `m`: cells multiply by `d + 1`. -/
theorem cellCount_succ (d m : Nat) : cellCount d (m + 1) = (d + 1) * cellCount d m := by
  unfold cellCount
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Level `m + 1` has `d + 1` times as many edges as level `m`. -/
theorem edgeCount_succ (d m : Nat) : edgeCount d (m + 1) = (d + 1) * edgeCount d m := by
  unfold edgeCount
  rw [cellCount_succ, Nat.mul_left_comm]

end Simplex
end EvgenyTheorem
