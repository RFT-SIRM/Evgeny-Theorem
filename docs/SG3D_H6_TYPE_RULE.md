# The type rule of the H⁶ block law

`docs/SG3D_H6_BLOCK_LAW.md` assigns to every level-one block of $SG_d(m)$ one of the types
I, E0, E1, G, L, and the weights of the block depend only on its type. This note records where the
type comes from.

## The type as a graph-theoretic datum

For a block write $v_0,v_1$ for its corners 0 and 1 and $m_{01}$ for the common vertex of its cells 0
and 1; the designated edges $D_0=(v_0,m_{01})$ and $D_1=(m_{01},v_1)$ form a path. Let $\deg v_0$,
$\deg v_1$ be the degrees in the whole graph ($d$ for a corner of the graph, $2d$ for a glued corner)
and let $c_6$ be the number of simple 6-cycles through the path $v_0m_{01}v_1$ that leave the block.
`computational/sg_simplex_h6_type_rule.py` checks that

| type | $(\deg v_0,\deg v_1,c_6)$ |
|---|---|
| I | $(d,\,d,\,0)$ |
| E0 | $(d,\,2d,\,0)$ |
| E1 | $(2d,\,d,\,0)$ |
| G | $(2d,\,2d,\,0)$ |
| L | $(2d,\,2d,\,1)$ |

holds for every block, for $d=2$ at $m=1,\dots,4$, $d=3$ at $m=1,2,3$, $d=4$ at $m=1,2,3$ and
$d=5$ at $m=1,2$. So the type is determined by the degrees of the two designated corners and by
whether the path is closed by a 6-cycle through neighbouring blocks.

## The term of type L

Let $B$ be the block at position $\ell\ge2$ inside its parent. Its corners 0 and 1 are glued to the
sibling blocks at positions 0 and 1, and those two siblings are glued to each other, so there is exactly
one 6-cycle leaving $B$ through the path $v_0m_{01}v_1$: it runs through $B$, the sibling at
position 1 between its corners $\ell$ and 0, and the sibling at position 0 between its corners 1
and $\ell$. The paths in the two siblings contain no designated edge, so the holonomy of the
cycle is $W=U_0U_1$, the product of the rotations of cells 0 and 1 of $B$, and
$$\mathrm{Re}\,\mathrm{Tr}\,W=2\cos^2\varphi-2\sin^2\varphi\,(n_0\cdot n_1),$$
against $2\cos^2\varphi-2\sin^2\varphi$ for the control. A simple 6-cycle gives 12 closed walks of
length 6, all in $\mathrm{Tr}\,A^6$, so it adds
$12\cdot2\sin^2\varphi\,(1-n_0\cdot n_1)=2s^2\cdot12\,(1-n_0\cdot n_1)$ to $\Delta_6$. In the notation of
the block law this is the extra weight $-12$ of $W^{(0)}_{01}$ for type L, independent of $d$.
For a block at position 0 or 1 there is no such cycle, because its corner 0 (resp. 1) is a corner
of the parent. The other types have $c_6=0$.

## The corner degrees

The remaining differences between the types are the corrections for a glued corner 0 or 1 given
in `docs/SG3D_H6_BLOCK_LAW.md`. They enter through the degrees of $v_0$ and $v_1$, which appear as
weights in the terms $\mathrm{Tr}(D^aA^b)$ of the expansion of $\mathrm{Tr}\,H^6$ for the cycles through these
corners. The corners $v_j$, $j\ge2$, lie on no cycle with two designated edges, which is why a corner
of the graph at a position $j\ge2$ does not change the weights. The formulas for the corrections were
fitted and verified exactly (see the block law); they have not been derived term by term from the
expansion.

Tests: `tests/test_sg_simplex_h6_type_rule.py`.
