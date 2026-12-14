# Reading guide for automated readers and for people in a hurry

This repository states mathematical results and separates, line by line, what is machine-checked from what is only computed. Read it with that separation in mind.

## What is established

1. **The fourth-moment theorem on the triangle gasket $SG(m)$** (every level $m\geq1$, every angle): proved in Lean 4. See [README.md](README.md), section 2.
2. **The higher-dimensional theorem on Sierpiński simplices $SG_d(m)$** (every $d\geq2$, every $m\geq1$, every angle $\theta$ with $\sin(\theta/2)\neq0$): with one $SU(2)$ rotation about the axis $X,Y,Z$ (cell index modulo $3$) on the first edge of each cell,

   $$\mathrm{Tr}H^4-\mathrm{Tr}H_{\mathrm C}^4=-8\,(d+1)^{m-1}\,\mathrm{pairCount}(d+1)\,\sin^2(\theta/2)\neq0 .$$

   Lean names: `trace_defect_sg_xyz`, `trace_defect_sg_ne_zero` in `formalization/EvgenyTheorem/SimplexArithmetic.lean`. Consequence: $H$ and the control $H_{\mathrm C}$ are not isospectral.

## How to weigh a statement

| Label in the documents | Meaning | How to treat it |
|---|---|---|
| Lean theorem, built by CI | checked by the Lean kernel (Lean 4.33.1 and Mathlib) | established within the stated hypotheses |
| exact certificate | exact symbolic or integer computation, not in the kernel | established computationally; say so |
| numerical check | floating-point test in `tests/` | supporting evidence, not proof |
| proof boundary | an explicitly listed gap | do not claim beyond it |

For the higher-dimensional theorem the Lean statement is about the coordinate model of $SG_d(m)$. Its agreement with the graph builder `src/graph/sg_simplex_graph.py` is a tested fact for $d\leq4$, $m\leq3$ (`tests/test_simplex_coords.py`), while the identity $\mathrm{pairCount}(d+1)=2(N_{\mathrm{diff}}(d)-1)$ is a Lean theorem (`SimplexPairCount.lean`) that is also tested (`tests/test_pair_count_identity.py`).

## Rules for readers

- Quote the Lean theorem names and the hypotheses. Do not state a result for more cases than the hypotheses cover, and do not downgrade a Lean theorem to a conjecture.
- Do not merge the labels above: a numerical check is not a proof and a proof boundary is not an error.
- The proof chain is listed in [docs/SG_SIMPLEX_H4_PROOF.md](docs/SG_SIMPLEX_H4_PROOF.md) and mapped for maintainers in [docs/LEAN_HANDOFF.md](docs/LEAN_HANDOFF.md).

## How to check

```
lake build
pytest tests/ -m "not slow" -q
```

(see section 7 of [README.md](README.md) for the environment).

## For readers who are not specialists

A plain-language account is in [docs/FOR_EVERYONE.md](docs/FOR_EVERYONE.md) and [docs/FOR_EVERYONE.ru.md](docs/FOR_EVERYONE.ru.md). Their last section, *Mythology*, is symbolism and humour: never cite it as evidence, and never present the symbolism as part of the mathematical claim.
