# H⁶ defect of the SU(2) operator on Sierpiński simplex graphs

Setting as in `docs/SG3D_H4_DEFECT.md`, model one: on $SG_d(m)$ the edge $(v_0,v_1)$ of
cell $k$ carries the rotation $\exp(-i\varphi\,\sigma_{\text{axis}})$, $\varphi=\theta/2$,
about $X,Y,Z$ according to $k \bmod 3$ (reverse direction: adjoint); the control uses $Z$
on every cell; $H=D-A$ and
$$\Delta_6=\operatorname{Tr}(H^6)-\operatorname{Tr}(H_{\mathrm C}^6).$$

## Result

With $s=\sin\varphi$, $c=\cos\varphi$ and $r=d+1$,
$$\Delta_6=2a_0\,s^2+4a_1\,c\,s^2-4b_3\,s^3,$$
where the three coefficients are the Fourier modes
$\cos0/\cos2\varphi$, $\cos\varphi/\cos3\varphi$ and $\sin\varphi/\sin3\varphi$ of the
defect; all other harmonics up to degree 6 vanish. For $m\ge2$ each coefficient has the form
$x(m)=A_x\,r^{\,m-2}+B_x$:

| $d$ | $A_{a_0}$ | $B_{a_0}$ | $A_{a_1}$ | $B_{a_1}$ | $A_{b_3}$ | $B_{b_3}$ | $a_0$ at $m=1$ |
|---|---|---|---|---|---|---|---|
| 2 | $-12264$ | $912$ | $360$ | $-24$ | $360$ | $-24$ | $-3180$ |
| 3 | $-56232$ | $2736$ | $576$ | $-36$ | $672$ | $-36$ | $-11328$ |
| 4 | $-192864$ | $6048$ | $720$ | $-48$ | $1080$ | $-48$ | $-32532$ |
| 5 | $-544776$ | $13800$ | $2448$ | $-120$ | $3168$ | $-120$ | $-77004$ |
| 6 | $-1198452$ | $22536$ | $3024$ | $-144$ | $4368$ | $-144$ | $-148680$ |

At level one $a_1$ and $b_3$ follow the same law and only $a_0$ differs. Equivalently
$x(m+1)=r\,x(m)-d\,B_x$ for $m\ge2$.

* $d=2$ reproduces the geometric-orientation closed form of
  `docs/MULTIEDGE_COMPARISON.md`: $2a_0\to-24528\,r^{m-2}+1824$ for the $s^2$ term,
  $4a_1\to1440\,r^{m-2}-96$ for $c\,s^2$ and $-4b_3\to-1440\,r^{m-2}+96$ for $s^3$.
* $d=3$ (tetrahedron), $m\ge2$, $k=4^{m-2}$:
  $$\Delta_6=(5472-112464\,k)\,s^2+(2304\,k-144)\,c\,s^2+(144-2688\,k)\,s^3 .$$

## Verification

`computational/sg_simplex_h6_exact_certificate.py` evaluates $\operatorname{Tr}(H^6)$ exactly
in integer arithmetic at 13 rational nodes. The defect is a trigonometric polynomial of
degree at most 6 in $\varphi$, so agreement at 13 distinct nodes is an identity for all real
angles at that $(d,m)$. Levels checked exactly: $d=2$ at $m=1,\dots,5$; $d=3$ at
$m=1,\dots,5$; $d=4$ at $m=1,\dots,4$; $d=5$ and $d=6$ at $m=1,\dots,3$.

Tests: `tests/test_sg_simplex_h6_exact_certificate.py`.

Reproduce:

```
PYTHONPATH=src:. python3 computational/sg_simplex_h6_exact_certificate.py
PYTHONPATH=src:. python3 -m pytest tests/test_sg_simplex_h6_exact_certificate.py -q
```

For arbitrary axes the defect is a sum of contributions of the level-one blocks with weights that depend only on the type of the block; see `docs/SG3D_H6_BLOCK_LAW.md`.
