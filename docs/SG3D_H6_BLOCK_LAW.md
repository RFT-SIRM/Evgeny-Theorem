# Block law for the H⁶ defect with arbitrary axes

Setting as in `docs/SG3D_H6_DEFECT.md` with arbitrary unit axes $n_k$ in place of
$X,Y,Z$ by $k \bmod 3$: on $SG_d(m)$ the edge $(v_0,v_1)$ of cell $k$ carries
$U_k=\cos\varphi\,I-i\sin\varphi\,(n_k\cdot\sigma)$, $\varphi=\theta/2$; the control uses one
common axis; $\Delta_6=\mathrm{Tr}H^6-\mathrm{Tr}H_{\mathrm C}^6$.

## Statement

With $s=\sin\varphi$ and $c=\cos\varphi$,
$$\Delta_6=\sum_{b}\Bigl(2a_{0,b}\,s^2+4a_{1,b}\,c\,s^2-4b_{3,b}\,s^3\Bigr),$$
the sum over the $(d+1)^{m-1}$ level-one blocks, where for the cells $n_0,\dots,n_d$ of block
$b$ (local indices)
$$a_{0,b}=\sum_{i<j}W^{(0)}_{ij}\,(n_i\cdot n_j-1),\quad
a_{1,b}=\sum_{i<j}W^{(1)}_{ij}\,(n_i\cdot n_j-1),\quad
b_{3,b}=\sum_{j\ge2}W^{(3)}\det(n_0,n_1,n_j).$$
No term couples cells of different blocks. The weights depend only on the *type* of the
block:

| type | blocks |
|---|---|
| I | the whole graph ($m=1$) |
| E0, E1 | the extreme block whose local corner 0 (resp. 1) is a corner of the graph: all digits of the block index in base $d+1$ equal to 0 (resp. 1) |
| L | last digit of the block index at least 2 |
| G | every other block |

## Weights

Weights of $a_0$ (pairs $(i,j)$), $a_1$ and $b_3$ (coefficient of $\det(n_0,n_1,n_j)$).

**d = 2**

| type | $W^{(0)}_{01},W^{(0)}_{02},W^{(0)}_{12}$ | $W^{(1)}_{01},W^{(1)}_{02},W^{(1)}_{12}$ | $W^{(3)}$ |
|---|---|---|---|
| I | $-12,\ 1596,\ 1596$ | $96,\ -96,\ -96$ | 96 |
| E0 | $-12,\ 1596,\ 2052$ | $108,\ -108,\ -108$ | 108 |
| E1 | $-12,\ 2052,\ 1596$ | $108,\ -108,\ -108$ | 108 |
| G | $-12,\ 2052,\ 2052$ | $120,\ -120,\ -120$ | 120 |
| L | $-24,\ 2052,\ 2052$ | $120,\ -120,\ -120$ | 120 |

**d = 3** (pairs $01$; $02,03$; $12,13$; $23$)

| type | $W^{(0)}$ | $W^{(1)}$ | $W^{(3)}$ |
|---|---|---|---|
| I | $-72;\ 2940;\ 2940;\ 2580$ | $264;\ -132;\ -132;\ 24$ | 132 |
| E0 | $-72;\ 2940;\ 3876;\ 2544$ | $300;\ -150;\ -150;\ 24$ | 150 |
| E1 | $-72;\ 3876;\ 2940;\ 2544$ | $300;\ -150;\ -150;\ 24$ | 150 |
| G | $-72;\ 3876;\ 3876;\ 2508$ | $336;\ -168;\ -168;\ 24$ | 168 |
| L | $-84;\ 3876;\ 3876;\ 2508$ | $336;\ -168;\ -168;\ 24$ | 168 |

## Weights for every dimension

For $d\ge2$ the weights are given by formulas in $d$. Write $k$ for the number of glued
corners among the local corners 0 and 1 of the block ($k=0,1,1,2,2$ for the types I, E0/E1,
G/L; E0 has corner 1 glued and corner 0 global, E1 the reverse). The weights of the whole graph
(type I) are
$$W^{(0)}_{01}=-12(2d-3)(d-1),\quad W^{(0)}_{0j}=W^{(0)}_{1j}=192d^2+384d+60,\quad
W^{(0)}_{ij}=276d^2+168d-408\ \ (2\le i<j),$$
$$W^{(1)}_{01}=12(3d+2)(d-1),\quad W^{(1)}_{0j}=W^{(1)}_{1j}=-12(3d+2),\quad
W^{(1)}_{ij}=24,\quad W^{(3)}=36d+24,$$
and a block of type E0, E1, G or L changes them by

* $W^{(0)}_{0j}$ increases by $12d(7d+5)$ if corner 0 is glued, and $W^{(0)}_{1j}$ increases by
  the same amount if corner 1 is glued;
* $W^{(0)}_{ij}$ for $2\le i<j$ changes by $-12d\,k$;
* $W^{(1)}_{01}$ increases by $6d(d-1)\,k$, and $W^{(1)}_{0j},W^{(1)}_{1j}$ change by $-6d\,k$;
* $W^{(3)}$ increases by $6d\,k$;
* for type L only, $W^{(0)}_{01}$ changes by $-12$.

For $d=2$ and $d=3$ these reproduce the tables above. They were fitted on $d=2,3,4$ and then
confirmed on $d=5$, where block weights measured independently agree for the types I, E0, E1 and
L in every entry (the class sums $g_{01}$, $\sum_j g_{0j}$, $\sum_j g_{1j}$, $\sum g_{ij}$ and
$\sum_j\det(n_0,n_1,n_j)$ were measured; the exact checks below test every individual pair).

A block contributes nothing when all its axes equal the control axis, since every factor
$n_i\cdot n_j-1$ vanishes and the determinants are zero.

## The level law

For $m\ge2$ the numbers of blocks of each type are $1,1$ for E0, E1, $(d-1)(d+1)^{m-2}$ for L
and $(d+1)^{m-1}-2-(d-1)(d+1)^{m-2}$ for G. They are affine in $(d+1)^{m-2}$. For the axes $X,Y,Z$ by $k\bmod3$ the Gram entries
and determinants of a block do not depend on the position of the block (two cells have equal
axes exactly when their local indices agree modulo 3, and a cyclic shift of $X,Y,Z$ keeps
the orientation), so the defect is a fixed combination of the type counts, which gives
the form $A\,(d+1)^{m-2}+B$ of `docs/SG3D_H6_DEFECT.md`; the law reproduces those tables
(`tests/test_sg_simplex_h6_block_law.py`).

## Verification

`computational/sg_simplex_h6_block_law.py` compares the law with the exact $\mathrm{Tr}H^6$
(rational arithmetic) at 13 rational angle nodes, which determines the degree-6
trigonometric polynomial at each $(d,m)$, for non-orthogonal rational unit axes such as
$(3/5,4/5,0)$ and $(2/3,1/3,2/3)$ and several axis assignments. Checked exactly: $d=2$ at
$m=1,\dots,5$, $d=3$ at $m=1,2,3$, $d=4$ at $m=1,2,3$, $d=5$ at $m=1,2$ and $d=6$ at $m=1$. The weights were obtained by randomizing the axes of
one block while all other cells carry the control axis and fitting the Fourier coefficients of
the defect to the Gram entries and triple products of that block; the fit residuals were at
the level of $10^{-10}$ and all weights are integers.

Tests: `tests/test_sg_simplex_h6_block_law.py`.
