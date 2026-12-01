# H⁴ defect of the SU(2) operator on Sierpiński simplex graphs

This note records the fourth-moment defect for an SU(2) connection on the Sierpiński
simplex graph $SG_d(m)$ built by `src/graph/sg_simplex_graph.py`
($d=2$ is the triangle graph, $d=3$ the Sierpiński tetrahedron graph).

## Operator

Cells $k=0,1,\dots$ are taken in the order returned by `sg_simplex_graph_with_cells`.
Cell $k$ carries rotations about the axis $X,Y,Z$ according to $k \bmod 3$. On the
directed edge $v_i\to v_j$ ($i<j$) of a cell the rotation is
$U=\cos(\theta/2)\,I-i\sin(\theta/2)\,\sigma_{\text{axis}}$; the reverse direction carries
$U^\dagger$. The operator is $H=D-A$ with $D$ the vertex degree and $A[x,y]=U(x\to y)$.
The control $H_{\mathrm{C}}$ uses the $Z$ axis on every cell, and
$$\Delta_4=\operatorname{Tr}(H^4)-\operatorname{Tr}(H_{\mathrm{C}}^4).$$

Two models, kept separate:

* **one** – only the edge $(v_0,v_1)$ of each cell carries a rotation (geometric
  orientation, as in `docs/ORIENTATION_NOTE.md`);
* **all** – every edge $(v_i,v_j)$, $i<j$, of each cell carries the same angle $\theta$.

## Results

With $\varphi=\theta/2$ and $s=\sin\varphi$.

**Model one.** For every dimension $d$ and level $m\ge 1$:
$$\Delta_4=-16\,\bigl(N_{\mathrm{diff}}(d)-1\bigr)\,(d+1)^{m-1}\,s^2,$$
where $N_{\mathrm{diff}}(d)=\binom{d+1}{2}-\sum_{a=0}^{2}\binom{n_a}{2}$ and
$n_a=\#\{k\le d:\ k\bmod 3=a\}$ is the number of pairs of level-one copies whose axes
differ. The constant $c_d=16(N_{\mathrm{diff}}-1)$ takes the values

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| $c_d$ | 0 | 32 | 64 | 112 | 176 | 240 | 320 | 416 | 512 |

* $d=2$: $\Delta_4=-32\cdot 3^{m-1}s^2$, the geometric-orientation closed form of
  `docs/MULTIEDGE_COMPARISON.md`.
* $d=3$ (tetrahedron): $\Delta_4=-16\cdot 4^{m}\,s^2=-64\cdot 4^{m-1}s^2$.

**Model all.** $\Delta_4=(d+1)^{m-1}\bigl(a_0+\sum_{k=1}^{4}a_k\cos k\varphi+b_k\sin k\varphi\bigr)$
with integer coefficients

| $d$ | $a_0,\dots,a_4$ | $b_0,\dots,b_4$ |
|---|---|---|
| 2 | $-28,\ 48,\ 24,\ -48,\ 4$ | $0,\ 144,\ -8,\ -48,\ 4$ |
| 3 | $-184,\ 432,\ 120,\ -432,\ 64$ | $0,\ 432,\ -24,\ -144,\ 12$ |
| 4 | $-652,\ 1152,\ 496,\ -1152,\ 156$ | $0,\ 576,\ 0,\ -192,\ 0$ |

## Verification

`computational/sg_simplex_h4_exact_certificate.py` evaluates $\operatorname{Tr}(H^4)$
exactly in integer arithmetic at nine rational nodes. For fixed $(d,m)$ the defect is a
trigonometric polynomial of degree at most 4 in $\varphi$, so agreement at nine distinct
nodes is an identity for all real angles at that $(d,m)$.

Levels checked exactly:

* model one: $d=1$ at $m=3$; $d=2$ at $m=1,\dots,4$; $d=3$ at $m=1,\dots,5$; $d=4$ at
  $m=1,2,3$; $d=5,6$ at $m=1,2$; $d=7,8,9$ at $m=1$;
* model all: $d=2$ at $m=1,\dots,5$; $d=3$ at $m=1,\dots,4$; $d=4$ at $m=1,2,3$.

Tests: `tests/test_sg_simplex_h4_exact_certificate.py`.

Reproduce:

```
PYTHONPATH=src:. python3 computational/sg_simplex_h4_exact_certificate.py
PYTHONPATH=src:. python3 -m pytest tests/test_sg_simplex_h4_exact_certificate.py -q
```

## Short cycles on $SG_d(m)$

With $n=d+1$, `computational/sg_simplex_cycle_inventory.py` enumerates the simple
cycles of length 3 and 4 and splits them into those lying inside one cell and those
crossing cells. Exact enumeration agrees with

| cycles | count |
|---|---|
| triangles inside a cell | $n^{m}\binom{n}{3}$ |
| 4-cycles inside a cell | $n^{m}\cdot 3\binom{n}{4}$ |
| triangles crossing cells | $n^{m-1}\binom{n}{3}$ |
| 4-cycles crossing cells | $n^{m-1}\cdot\dfrac{n(n-1)(n-2)(5n-11)}{8}$ |

In every computed case the crossing cycles of length at most 4 are exactly those lying in
the level-one blocks (n cells glued at their corners), and there are $n^{m-1}$ such blocks. For the tetrahedron graph
($n=4$) a level-one block has 16 triangles and 12 four-cycles inside the four cells
and 4 triangles and 27 four-cycles crossing them (the 6 gluing points form an
octahedron). Checked for $d=2$ at $m=1,2,3$, $d=3$ at $m=1,2,3$, $d=4$ at $m=1,2$,
and $d=5,6,7$ at $m=1$ (the crossing 4-cycle count per block for $n=3,\dots,8$).

Tests: `tests/test_sg_simplex_cycle_inventory.py`.

## Lean: counts with the dimension as a parameter

`formalization/EvgenyTheorem/SimplexCounts.lean` depends only on the Lean core library
and proves, for every dimension $d$ and level $m$: the number of cells is
$(d+1)^m$ and multiplies by $d+1$ from level $m$ to $m+1$; the number of edges is
$\frac{d(d+1)}{2}(d+1)^m$ and multiplies by $d+1$ as well; and the vertex count follows
from the incidence relation (the $d+1$ corners lie in one cell, every other vertex in
exactly two), giving $2|V|=(d+1)^{m+1}+d+1$. The theorems use only `propext` and
`Quot.sound`.

## Cycle expansion for model one

For $H=D-A$ the terms $\operatorname{Tr}(D^3A)$ vanish and $\operatorname{Tr}(D^2A^2)$,
$\operatorname{Tr}(DADA)$ do not depend on the rotations, so
$$\Delta_4=-8\sum_{\text{triangles}}(d_a+d_b+d_c)\,\delta\operatorname{Re}\operatorname{Tr}W
+8\sum_{\text{4-cycles}}\delta\operatorname{Re}\operatorname{Tr}W,$$
where $W$ is the holonomy of the cycle and $\delta$ is the value for $H$ minus the value
for the control. `computational/sg_simplex_h4_cycle_expansion.py` checks, by exact
enumeration, that

* every triangle carries at most one rotated edge, so triangles contribute nothing;
* every 4-cycle carries 0, 1 or exactly 2 rotated edges, and with two they lie in
  different cells and are traversed in opposite directions;
* for two rotated edges with unit axes $n_i,n_j$ the holonomy trace is
  $2(\cos^2\varphi+\sin^2\varphi\,n_i\cdot n_j)$ against $2$ for the control, so
  $\delta\operatorname{Re}\operatorname{Tr}W=-2s^2(1-n_i\cdot n_j)$, which is $-2s^2$
  for different axes and $0$ for equal axes;
* the 4-cycles with two rotated edges correspond one to one to the pairs of cells in a
  level-one block except the pair of its first two cells.

Each such pair with different axes therefore contributes $-16s^2$, and the excluded pair
$(0,1)$ always has different axes, which is the origin of the $-1$ in
$N_{\mathrm{diff}}(d)-1$. Every level-one block has the same number of pairs with
different axes, and there are $(d+1)^{m-1}$ blocks, which gives
$\Delta_4=-16\,(N_{\mathrm{diff}}-1)(d+1)^{m-1}s^2$.

Checked for $d=2$ at $m=1,2,3$, $d=3$ at $m=1,2,3$, $d=4$ at $m=1,2$ and $d=5,6$ at
$m=1$; the sum over cycles agrees with the closed form to machine precision at several
angles. Tests: `tests/test_sg_simplex_h4_cycle_expansion.py`.

## Arbitrary axes

The cycle expansion gives the defect for any assignment of unit axes $n_k$ to the cells,
not only $X,Y,Z$ by $k \bmod 3$. For model one, with the control using one common axis,
$$\Delta_4=-16\,s^2\sum_{b}\ \sum_{\substack{i<j\\ (i,j)\neq(0,1)}}\bigl(1-n_{(d+1)b+i}\cdot n_{(d+1)b+j}\bigr),$$
where $b$ runs over the $(d+1)^{m-1}$ level-one blocks and $i,j$ over the $d+1$ cells of a
block. For orthogonal axes $X,Y,Z$ by $k\bmod 3$ this is
$-16\,(N_{\mathrm{diff}}(d)-1)(d+1)^{m-1}s^2$; equal axes give $0$.

`computational/sg_simplex_h4_general_axes.py` checks the formula exactly for rational unit
axes that are not orthogonal, for example $(3/5,4/5,0)$ and $(2/3,1/3,2/3)$, at nine
rational angle nodes, for $d=2$ at $m=1,2,3$, $d=3$ at $m=1,2,3$, $d=4$ at $m=1,2$ and
$d=5$ at $m=1$. Tests: `tests/test_sg_simplex_h4_general_axes.py`.

A written proof of the model-one formula for all $d$ and $m$, with the structural facts it uses, is in `docs/SG_SIMPLEX_H4_PROOF.md`; the facts are checked on the built graphs by `tests/test_sg_simplex_block_structure.py`.
