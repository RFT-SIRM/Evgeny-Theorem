# The H⁴ defect on Sierpiński simplex graphs: proof for all $d$ and $m$

**Statement.** Let $d\ge 1$, $m\ge 1$. Cell $k$ of $SG_d(m)$ carries the rotation
$U_k=\cos\varphi\,I-i\sin\varphi\,(n_k\cdot\sigma)$, $\varphi=\theta/2$, on its edge
$(v_0,v_1)$ (directed $v_0\to v_1$) and the identity on its other edges; the reverse
direction carries $U_k^\dagger$. The control puts the same axis $n_0'$ on every cell.
With $H=D-A$ and $s=\sin\varphi$,
$$\Delta_4=\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4
=-16\,s^2\sum_{b=0}^{(d+1)^{m-1}-1}\ \sum_{0\le i<j\le d,\ (i,j)\ne(0,1)}
\bigl(1-n_{(d+1)b+i}\cdot n_{(d+1)b+j}\bigr).$$
For the axes $X,Y,Z$ by $k \bmod 3$ this equals
$-16\,(N_{\mathrm{diff}}(d)-1)(d+1)^{m-1}s^2$.

The argument below is written out by hand; its structural inputs (Facts 1–4) are also
checked on the constructed graphs by `tests/test_sg_simplex_block_structure.py` and the
formula by the exact certificates of `docs/SG3D_H4_DEFECT.md`. It is not formalized in Lean.

## 0. Blocks, labels, designated edges

Cells are listed copy by copy, so the cells of the $b$-th *level-one block* have indices
$(d+1)b,\dots,(d+1)b+d$, and each block is a copy of $SG_d(1)$ with the vertex order
inherited from the construction. In a block call $v_i$ the vertex of cell $i$ lying in no
other cell of the block (a *corner*) and $m_{ij}=m_{ji}$ the common vertex of cells $i$
and $j$. Then cell $i$ is the clique on $\{v_i\}\cup\{m_{ij}:j\ne i\}$, two midpoints are
adjacent exactly when their index pairs meet, and $v_i$ is adjacent exactly to the
$m_{ij}$. Every edge lies in exactly one cell. The designated edges are

$$D_0=(v_0,m_{01}),\qquad D_1=(m_{01},v_1),\qquad D_i=(m_{0i},m_{1i})\ \ (i\ge 2),$$

directed as written (copy $i$ maps the base vertices $0,1$ to $m_{0i},m_{1i}$, with
$m_{00}=v_0$ and $m_{11}=v_1$).

**Fact 1.** Two distinct blocks share at most one vertex, and a shared vertex is a corner
of both. **Fact 2.** The corners of a block are pairwise non-adjacent, so any two have
distance 2. **Fact 3.** Every block has the structure and designated edges above. These
follow from the construction (copies of the previous level meet only in corner points) and
are checked on the built graphs.

## 1. Reduction to cycles

Write $A[x,y]=U(x\to y)$ on edges, $A[y,x]=U(x\to y)^\dagger$, and $D=\deg\cdot I$. Then
$$\mathrm{Tr}H^4=\mathrm{Tr}D^4+4\mathrm{Tr}(D^2A^2)+2\mathrm{Tr}(DADA)
-4\mathrm{Tr}(DA^3)+\mathrm{Tr}A^4,$$
because $\mathrm{Tr}(D^3A)=0$. Since $U U^\dagger=I$, $\mathrm{Tr}(D^2A^2)$ and
$\mathrm{Tr}(DADA)$ equal sums of degrees and do not depend on the rotations.

A closed walk of length 3 is a triangle. A closed walk $x_0x_1x_2x_3x_0$ of length 4 with
$x_0=x_2$ or $x_1=x_3$ has holonomy $I$ ($U U^\dagger=I$ twice); otherwise all four
vertices are distinct, a simple 4-cycle. A triangle $\{a,b,c\}$ gives 6 closed walks and
contributes $-4(d_a+d_b+d_c)\cdot 2\mathrm{Re}\mathrm{Tr}W$; a simple 4-cycle
gives 8 closed walks and contributes $8\mathrm{Re}\mathrm{Tr}W$ ($W$ the
holonomy). Hence
$$\Delta_4=-8\sum_{\text{triangles}}(d_a+d_b+d_c)\,\delta_T+8\sum_{\text{4-cycles}}\delta_C,
\qquad \delta=\mathrm{Re}\mathrm{Tr}W-\mathrm{Re}\mathrm{Tr}W_{\mathrm C}.$$
A cycle with no designated edge has $W=I$, and with exactly one has $W=U_k^{\pm1}$, whose
real trace is $2\cos\varphi$ for every axis; in both cases $\delta=0$.

## 2. Cycles of length at most 4 stay in one block

Let a simple cycle $C$ of length $\le 4$ use edges of at least two blocks. Going around
$C$, cut it into maximal arcs inside single blocks $B_1,\dots,B_r$ ($r\ge 2$); consecutive
arcs meet in a vertex shared by two blocks. If $r=2$ the two blocks would share two
distinct vertices, contradicting Fact 1; so $r\ge 3$. Each arc joins two distinct shared
vertices, which are corners of its block (Fact 1), hence has length $\ge 2$ (Fact 2). So
$|C|\ge 2r\ge 6$, a contradiction. Therefore every cycle of length 3 or 4 lies in one
block, and the rest of the proof takes place in a single block.

## 3. Cycles with at least two designated edges in a block

*No two designated edges share a vertex except $D_0,D_1$ (at $m_{01}$).* The rungs $D_i$
$(i\ge2)$ are disjoint from each other and from $D_0,D_1$.

*Triangles.* A triangle with two designated edges would need them to share a vertex, so
they are $D_0,D_1$, and the third edge would join $v_0$ to $v_1$, which are not adjacent.
So every triangle has at most one designated edge and $\delta_T=0$.

*4-cycles.* Three designated edges in a 4-cycle contain two adjacent ones, i.e. $D_0,D_1$.
A 4-cycle through $m_{01}$ using both would need a common neighbour of $v_0$ and $v_1$
other than $m_{01}$; there is none (the neighbours of $v_0$ are the $m_{0k}$, those of
$v_1$ the $m_{1k}$). So there are at most two designated edges and, if two, they are
opposite (disjoint) in the cycle. For a pair of disjoint designated edges $e=ab$, $e'=cd$
the cycle is completed by joining their endpoints in one of two ways:

* $(D_0,D_i)$, $i\ge2$: $v_0\sim m_{0i}$ but $v_0\not\sim m_{1i}$, and $m_{01}\sim m_{1i}$.
  Exactly one cycle: $v_0\to m_{01}\to m_{1i}\to m_{0i}\to v_0$.
* $(D_1,D_i)$, $i\ge2$: $v_1\sim m_{1i}$, $v_1\not\sim m_{0i}$, and $m_{01}\sim m_{0i}$.
  Exactly one cycle: $m_{01}\to v_1\to m_{1i}\to m_{0i}\to m_{01}$.
* $(D_i,D_j)$, $2\le i<j$: $m_{0i}\sim m_{0j}$ and $m_{1i}\sim m_{1j}$ (index pairs meet),
  while $m_{0i}\not\sim m_{1j}$ (the pairs $\{0,i\}$ and $\{1,j\}$ are disjoint). Exactly
  one cycle: $m_{0i}\to m_{1i}\to m_{1j}\to m_{0j}\to m_{0i}$.

In each cycle the other two edges are not designated, so it has exactly two designated
edges, one traversed along its direction and one against it. The pair $(D_0,D_1)$ gives no
cycle. Thus the 4-cycles with two designated edges correspond one to one to the pairs
$\{i,j\}\ne\{0,1\}$ of cells of the block, $\binom{d+1}{2}-1$ of them.

## 4. The holonomy trace

For such a cycle $W=U_iU_j^\dagger$ up to cyclic order and orientation, and
$$\mathrm{Tr}(U_iU_j^\dagger)=\mathrm{Tr}\bigl[(c-is\,n_i\!\cdot\!\sigma)(c+is\,n_j\!\cdot\!\sigma)\bigr]
=2c^2+2s^2\,n_i\!\cdot\!n_j,$$
while the control (both axes $n_0'$) gives $2$. So $\delta_C=-2s^2(1-n_i\cdot n_j)$.

## 5. Conclusion

By Sections 1–4 only the 4-cycles of Section 3 contribute, each with
$8\delta_C=-16s^2(1-n_i\cdot n_j)$, once per pair $\{i,j\}\ne\{0,1\}$ in each block. Summing
over the $(d+1)^{m-1}$ blocks gives the statement. For $X,Y,Z$ by $k\bmod3$, a pair
contributes $-16s^2$ if its axes differ and $0$ otherwise; the cells of a block have $d+1$
consecutive indices, so the residues $0,1,2$ occur $n_0,n_1,n_2$ times with the same
multiset of counts in every block, the number of pairs with different axes is
$N_{\mathrm{diff}}(d)=\binom{d+1}{2}-\sum_a\binom{n_a}{2}$, and the pair $(0,1)$ always has
different axes (consecutive residues), which gives $N_{\mathrm{diff}}(d)-1$. $\qquad\blacksquare$

## Remarks

* Fact 3 is where the designated edge $(v_0,v_1)$ (the first two vertices of a cell) enters;
  another choice of edge changes which pairs are excluded.
* The step from the statement to a Lean proof needs the construction of $SG_d(m)$ and
  Facts 1–3 as theorems about it. Twenty-four files are in Lean. `SimplexAxisTrace.lean` (Mathlib, built by CI) proves the holonomy trace of Section 4, $\mathrm{Tr}(U_nU_m^\dagger)=2\cos^2\varphi+2\sin^2\varphi\,n\cdot m$ for real axes, and the difference with the control; the other two use only the core library:
  `SimplexCounts.lean` (counts of cells, edges, vertices) and `SimplexAxisPairs.lean`
  (Section 5: the number of pairs of cells with different axes does not depend on the
  position of the block, `diffAxisPairs_shift`, and the first two cells of a block always
  have different axes, `first_two_axes_differ`).
  `H4Decomposition.lean` (Mathlib, built by CI) proves the algebra of Section 1: for diagonal $D$ and $A$
  with zero diagonal, $\mathrm{Tr}(D-A)^4=\sum d_i^4+4\mathrm{Tr}(D^2A^2)+2\mathrm{Tr}(DADA)
  -4\mathrm{Tr}(DA^3)+\mathrm{Tr}A^4$ (`trace_sub_pow4_diagonal`), with the two middle terms as sums over the
  entries of $A$ (`trace_sub_pow4_diagonal_sums`). `H4BlockTraces.lean` and `H4Walks.lean` write the middle traces, $\mathrm{Tr}(DA^3)$ and $\mathrm{Tr}A^4$ for
  block matrices as sums over closed walks, and evaluate the walks that backtrack (holonomy $\mathrm{adj}\cdot I$).
  `H4Defect.lean` combines them: for two families of unitary edge blocks with the same adjacency, $\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4$
  is $-4$ times a sum over triangle walks plus a sum over non-degenerate 4-walks (`trace_defect_H4`). `H4Model.lean`, `H4Triangles.lean`, `H4FourWalks.lean` and `H4Rotations.lean`
  put the rotations on designated edges and show: if no triangle has two designated edges, no non-degenerate 4-walk has two consecutive
  designated edges, and opposite designated edges of a 4-walk are traversed one along and one against their direction, then
  $\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4$ is the sum over such 4-walks of $-2\sin^2\varphi\,(1-n\cdot m)$ (`trace_defect_H4_rotations`).
  `SimplexBlock.lean` (core library only) defines one block for every $d$ and proves exactly these three conditions (`htri`, `hq`, `horient`),
  that is Section 3. `SimplexBlockCells.lean` (core library) gives the traversals of the cell edges and the closing table, `SimplexBlockCount.lean`
  turns the sum over closed walks into $2\sum_{i\ne j,\{i,j\}\ne\{0,1\}}$, and `SimplexBlockDefect.lean` combines everything: for one block ($m=1$),
  $\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4=4\sum_{i\ne j,\{i,j\}\ne\{0,1\}}(-2\sin^2\varphi)(1-n_i\cdot n_j)$ (`trace_defect_block`). `SimplexDecomp.lean` (core library) proves Section 2 abstractly: for any graph glued from copies of the block so that two distinct
  blocks share at most one vertex, a corner of both (Fact 1), every triangle and every non-degenerate 4-cycle lies in one block, and the
  three graph conditions (`htriW`, `hqW`, `horientW`) hold in the glued graph. `SimplexDecompPhi.lean` (core library) shows that adjacency and designated edges between vertices of one block are the same in the glued graph and in the block;
  `SimplexDecompSum.lean` writes a sum over closed 4-walks of the glued graph as a sum over the blocks; and `SimplexDecompDefect.lean` combines everything (`trace_defect_glued`):
  for any graph glued from blocks, $\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4=4\sum_b\sum_{i\ne j,\{i,j\}\ne\{0,1\}}(-2\sin^2\varphi)(1-n_{b,i}\cdot n_{b,j})$.
  `SimplexCoords.lean` (core library) shows that $SG_d(m)$ in integer barycentric coordinates is such a graph: the blocks are copies of $SG_d(1)$ shifted by
  $2Q(w)$ with $Q(w)=\sum_t 2^t e_{w_t}$, and Fact 1 holds because the shifts are even and $Q$ determines the address (`phiC_share_corner`, `phiC_share_unique`, `concreteDecomp`).
  `SimplexGlobal.lean`, `SimplexAxes.lean` and `SimplexArithmetic.lean` apply this to $SG_d(m)$ on its finite vertex set, show that the axis function exists, and prove
  with the axes $X,Y,Z$ by cell index (`trace_defect_sg_xyz`) $\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4=-8(d+1)^{m-1}\,\mathrm{pairCount}(d+1)\sin^2\varphi$, non-zero for $d\ge2$
  (`trace_defect_sg_ne_zero`). `SimplexPairCount.lean` proves the identification $\mathrm{pairCount}(d+1)=2(N_{\rm diff}(d)-1)$ with $N_{\rm diff}(d)=\binom{d+1}{2}-\sum_a\binom{n_a}{2}$. Nothing in the derivation of the theorem is left open in Lean; what is checked only by tests is the agreement of the coordinate model with the Python graph builder (`tests/test_simplex_coords.py`).
