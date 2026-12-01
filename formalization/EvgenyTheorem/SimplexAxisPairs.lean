/-!
# Pairs of cells with different axes in a level-one block

In `SG_d(m)` the `b`-th level-one block consists of the cells with indices
`(d+1) b, …, (d+1) b + d`, and the cell with index `k` carries the axis `X, Y, Z`
according to `k % 3`. This module shows that the number of pairs of cells of a block
with different axes does not depend on the position `b` of the block, and that the first
two cells of a block always have different axes. It depends only on the Lean core
library.
-/

namespace EvgenyTheorem
namespace Simplex

/-- Number of pairs `i < j < n` of consecutive cell indices starting at `a` whose axes
(`index % 3`) differ. -/
def diffAxisPairs (n a : Nat) : Nat :=
  ((List.range n).flatMap fun i =>
    (List.range n).filter fun j => decide (i < j ∧ (a + i) % 3 ≠ (a + j) % 3)).length

/-- Two indices differ modulo 3 after a common shift exactly when they differ before. -/
theorem shift_mod_three_ne (a i j : Nat) :
    (a + i) % 3 ≠ (a + j) % 3 ↔ i % 3 ≠ j % 3 := by
  omega

/-- The number of pairs with different axes does not depend on where the block starts. -/
theorem diffAxisPairs_shift (n a : Nat) : diffAxisPairs n a = diffAxisPairs n 0 := by
  unfold diffAxisPairs
  have h : ∀ i j : Nat,
      decide (i < j ∧ (a + i) % 3 ≠ (a + j) % 3) =
        decide (i < j ∧ (0 + i) % 3 ≠ (0 + j) % 3) := by
    intro i j
    simp only [decide_eq_decide]
    omega
  simp only [h]

/-- The first two cells of a block always have different axes. -/
theorem first_two_axes_differ (a : Nat) : a % 3 ≠ (a + 1) % 3 := by
  omega

end Simplex
end EvgenyTheorem
