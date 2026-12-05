# No cross-block terms in the H⁶ defect

`docs/SG3D_H6_BLOCK_LAW.md` states that the model-one defect $\Delta_6$ is a sum over the level-one
blocks of $SG_d(m)$ and that no term couples the axes of cells of different blocks. This note gives the
argument; it uses the facts of `docs/SG_SIMPLEX_H4_PROOF.md` (Section 0 and Section 2).

## What enters

In the expansion of $\mathrm{Tr}\,H^6$ with $H=D-A$ the rotations appear only through the holonomies of
closed walks made of the $A$-factors; the walks have at most 6 steps. A closed walk is obtained from simple
loops (2-loops are backtracks, with holonomy $I$) by loop erasure, and `computational/sg_simplex_h6_no_cross_block.py`
checks on all closed 6-walks of $SG_d(m)$ ($d=2$ at $m=1,2,3$ and $d=3$ at $m=2$) that every simple loop
of length 3 or 4 lies in one level-one block, and that a simple loop of length 6 either lies in one block or
meets exactly three blocks in two edges each.

The reason is the one of Section 2 of the fourth-moment proof: two blocks share at most one vertex, a shared
vertex is a corner of both, and two corners of a block are at distance 2. A simple cycle meeting two blocks
therefore meets at least three, and each block costs at least two edges, so a cycle of length at most 6 that
leaves a block is a hexagon through exactly three blocks. Three blocks that are pairwise glued are siblings
in a level-two block, and the hexagon runs through each of them between two corners.

## Closed walks that meet two blocks

* **Two loops at a glued vertex (figure eights).** Let $X$ and $Y$ be the holonomies of two loops in
  different blocks that meet at a vertex $v$. A closed walk that runs around both loops, based at any
  starting vertex, has trace $\mathrm{Tr}(X^{\varepsilon}Y^{\varepsilon'})$ with $\varepsilon,\varepsilon'=\pm1$ the directions of
  the two loops, and all four direction pairs occur (checked on the graphs above). For $SU(2)$ matrices
  $\mathrm{Tr}(XY)+\mathrm{Tr}(XY^{-1})=\mathrm{Tr}\,X\,\mathrm{Tr}\,Y$ and the traces are real, so the sum over the four
  direction pairs is $2\,\mathrm{Tr}\,X\,\mathrm{Tr}\,Y$. It depends on each loop separately and not on the relative position of
  the two axes. A triangle carries at most one designated edge, so $\mathrm{Tr}\,X$ and $\mathrm{Tr}\,Y$ are the same as for the
  control, and the figure eights contribute nothing to the defect that involves two blocks.
* **Hole hexagons.** The hexagon around the hole of a level-two block passes through three sibling blocks between
  pairs of their corners. A block contains designated edges on such a pass only if the pass goes between the corners 0 and 1
  (the path $v_0m_{01}v_1$). The block at position $c$ is passed between its corners $a$ and $b$, where $a,b$ are the positions of the other two
  siblings, so it is passed between its corners 0 and 1 only when the other two siblings are at positions 0 and 1. Hence at most one of
  the three blocks carries a rotation (checked on all hexagons above). The holonomy is a product of rotations
  of the cells of that single block; this is the term of type L in `docs/SG3D_H6_TYPE_RULE.md`.

## Conclusion

Every contribution to $\Delta_6$ that involves cells of two different blocks cancels in the sum over walk
directions, and the hexagons involve one block only. Hence $\Delta_6$ is a sum of contributions of single
blocks. The dependence of a block's contribution on the rest of the graph is through the number of outside
neighbours of its corners (`docs/SG3D_H6_TYPE_RULE.md`) and the hexagon through its siblings.

Tests: `tests/test_sg_simplex_h6_no_cross_block.py`.
