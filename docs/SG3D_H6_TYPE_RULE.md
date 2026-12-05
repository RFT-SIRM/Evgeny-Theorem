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

## The glued corners

Gluing the corner 0 or the corner 1 of a block to a neighbouring block changes the weights of the block
law by the corrections of `docs/SG3D_H6_BLOCK_LAW.md`. These corrections are exactly the effect of the
closed neighbourhood of the corner: attach to the corner $d$ pendant vertices, each joined by an edge with
the identity connection and carrying the degree $2d$ of a vertex of the neighbouring block, so that the
corner itself has degree $2d$. The isolated block with pendant vertices at the glued corners has the
weights of the types E0 (corner 1 glued), E1 (corner 0 glued) and G (both glued), and with no pendant
vertex those of the type I.
`computational/sg_simplex_h6_corner_model.py` checks this identity exactly (rational arithmetic, 13 angle
nodes, non-orthogonal rational axes) for $d=2,3,4$ and all four types, and for $d=5$ and the types I, E0, G.

More generally, give the corners 0 and 1 of the isolated block $p_0$ and $p_1$ pendant neighbours, of
any degree. With $r=d+1$ cells the weights of the block law are then
$$W^{(0)}_{01}=-12(2d-3)(d-1),\qquad W^{(0)}_{0j}=192d^2+384d+60+12p_0^2+(72d+60)\,p_0,$$
$$W^{(0)}_{1j}=192d^2+384d+60+12p_1^2+(72d+60)\,p_1,\qquad W^{(0)}_{ij}=276d^2+168d-408-12(p_0+p_1),$$
$$W^{(1)}_{01}=12(3d+2)(d-1)+6(d-1)(p_0+p_1),\quad W^{(1)}_{0j}=W^{(1)}_{1j}=-12(3d+2)-6(p_0+p_1),$$
$$W^{(1)}_{ij}=24,\qquad W^{(3)}=36d+24+6(p_0+p_1),$$
for $j\ge2$ and $2\le i<j$. They do not depend on the degrees of the pendant neighbours, and for
$(p_0,p_1)\in\{(0,0),(0,d),(d,0),(d,d)\}$ they are the weights of the types I, E0, E1, G. This is checked
exactly by `computational/sg_simplex_h6_corner_model.py` (`certify_pp`) for many pairs $(p_0,p_1)$ with
$d=2,\dots,5$ and for leaf degrees 1 and 5. The independence of the leaf degree is expected: an
excursion into a pendant neighbour that carries a factor $D$ there uses 3 of the 6 factors, and the
remaining 3 can only close a triangle or a backtrack, which carry no defect.

### Why the weights are polynomial of degree two in $p$ and independent of the degree

The $p$ pendant neighbours of a corner $v$ can be lumped. Let $s=(e_{w_1}+\dots+e_{w_p})/\sqrt p$. The
$p-1$ vectors of the leaf space orthogonal to $s$ are eigenvectors of $H$ with eigenvalue $q$, the degree of
a neighbour, and $H$ acts on the rest as the block with one extra vertex $s$, diagonal entry $q$ and
coupling $\sqrt p$ to $v$. Then $\mathrm{Tr}\,H^6=\mathrm{Tr}\,H_{\mathrm{lumped}}^6+2(p-1)q^6$, and the second term does
not depend on the rotations, so it cancels in the defect. The defect therefore depends on $p$ only through
the lumped model, which is defined for every real $p\ge0$. A contribution to $\Delta_6$ needs a closed walk
with at least four $A$-steps carrying two designated edges, so of the six factors of $H^6$ at most two remain
for the neighbour: one excursion $v\to s\to v$, or two factors $D_v=d+p$. An excursion with a factor $D$ at
$s$ would use three factors and leave only a triangle or a backtrack, which carry no defect; hence there is no
dependence on $q$, and the dependence on $p$ has degree at most two (two factors $D_v$ or one excursion).
`computational/sg_simplex_h6_lumped_leaves.py` checks numerically that the lumped model reproduces the weights above for
non-integer $p$ and for several values of $q$ (differences below $10^{-8}$).

The coefficient of $p_0^2$ in $W^{(0)}_{0j}$ comes from the 4-cycles $v_0\to m_{01}\to m_{1j}\to m_{0j}\to v_0$ with two
factors $D_{v_0}$: such a cycle carries the designated edges of the cells 0 and $j$ in opposite directions, its
holonomy gives $\delta\,\mathrm{Re}\,\mathrm{Tr}\,W=-2s^2(1-n_0\cdot n_j)$, and the words with two factors $D$ at $v_0$ and four
$A$-factors along it number 12 (6 starting positions, 2 directions). This gives $-24s^2(1-n_0\cdot n_j)=2s^2\cdot12\,(n_0\cdot n_j-1)$,
the coefficient 12 of $p_0^2$. The coefficient for $p_1^2$ in $W^{(0)}_{1j}$ is obtained in the same way from the cycles through $v_1$.

Part of the correction comes from the degree of the corner in $D$ alone (changing only the diagonal entry
from $d$ to $2d$ reproduces the corrections to $W^{(0)}_{ij}$, $W^{(1)}$ and $W^{(3)}$ and all but $12d$ of
the correction to $W^{(0)}_{0j}$, $W^{(0)}_{1j}$); the remaining $12d$ comes from the excursions
$v\to w\to v$ into the neighbouring block. Other corners ($v_j$, $j\ge2$) lie on no cycle with two
designated edges, which is why a corner of the graph at a position $j\ge2$ does not change the weights.
The polynomials have been verified exactly but not derived term by term from the expansion of
$\mathrm{Tr}\,H^6$.

Tests: `tests/test_sg_simplex_h6_type_rule.py`, `tests/test_sg_simplex_h6_corner_model.py`, `tests/test_sg_simplex_h6_lumped_leaves.py`.
