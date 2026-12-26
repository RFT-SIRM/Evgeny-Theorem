# SIRM-Studio integration: Evgeny's H⁴ trace-defect identity

This experiment submits the finite exact matrix operations for Evgeny's H⁴ identity to the local SIRM-Studio API. SIRM-Studio forwards them to SIRM-Core, which validates the task contracts and executes the supported operations through its pinned ARITHION adapter.

It does not import or reinterpret the Lean proof. The all-level, all-angle theorem remains the result formalized in `formalization/`; this experiment independently checks selected finite graph instances through the SIRM computation path.

## Exact test point

Choose

\[
\cos(\theta/2)=4/5,\qquad \sin(\theta/2)=3/5.
\]

The SU(2) edge matrices then have entries in \(\mathbb{Q}(i)\), so the complete calculation uses exact Gaussian rationals and no floating-point arithmetic.

The theorem predicts

\[
\Delta_m(H^4,\theta)=-16(3^{m-1}+1)\frac{9}{25}.
\]

Expected values:

| Refinement level \(m\) | Vertices | Hilbert-space dimension | Exact defect |
|---:|---:|---:|---:|
| 1 | 6 | 12 | \(-288/25\) |
| 2 | 15 | 30 | \(-576/25\) |
| 3 | 42 | 84 | \(-288/5\) |

## Why the calculation is blockwise

SIRM-Core currently limits each matrix task to 256 scalar entries. The full level-2 and level-3 operators exceed that limit. The runner partitions the operator into blocks with at most 16 rows and 16 columns. Each matrix multiplication, addition, and trace is submitted to `/api/compute`; no matrix multiplication is silently performed by the runner.

If \(B_{ab}\) denotes block \((a,b)\) of \(H^2\), Hermiticity gives

\[
\operatorname{Tr}(H^4)=\sum_a\operatorname{Tr}(B_{aa}B_{aa})
+2\sum_{a<b}\operatorname{Tr}(B_{ab}B_{ba}).
\]

The scalar reduction and the difference between the non-commuting and commuting-control traces are also submitted as exact \(\mathbb{Q}(i)\) scalar-expression tasks.

## Run

Start the pinned SIRM-Core service and SIRM-Studio locally as described in the [SIRM-Studio setup instructions](https://github.com/RFT-SIRM/SIRM-Studio#start-the-local-workspace). Keep both services bound to loopback.

From the root of a clean Evgeny-Theorem checkout:

```bash
python3 -m pip install -r reproducibility/requirements.txt
python3 reproducibility/sirm_studio_h4.py --levels 1 2 3 \\
  --output /tmp/sirm-studio-h4-report.json
```

The default Studio endpoint is `http://127.0.0.1:8770`. The endpoint can be changed with `--studio-url`, but only loopback HTTP URLs are accepted.

A successful run prints one exact-match line per level and writes a JSON report. The report records the Studio/Core/ARITHION versions, exact traces, exact defects, operation counts, and the evidence boundary.

The current level-1-through-3 run submits 295 computation requests. SIRM-Core records each POST operation in its local audit ledger. Request bodies remain excluded unless payload capture has separately been enabled in the Core configuration.

## Evidence boundary

The execution responses are classified as `EXACT_COMPUTATION`. Passing the runner establishes that the selected finite matrix calculations were evaluated exactly and match the formula at the specified rational angle and graph levels. It does not turn those responses into `KERNEL_CHECKED`, prove the theorem for every level or angle, or replace the Lean proof.

The Lean proof uses a broader mathematical statement and a different proof kernel. ARITHION proof-object v2 currently checks a restricted calculus for rational equalities; it is not a serialization of the Lean theorem. This experiment therefore uses Studio's exact-computation endpoint rather than claiming to re-prove the Lean theorem through the proof-object endpoint.

## Automated integration run

The repository's Tests workflow also contains a dedicated `sirm-studio-h4` job. For this experiment it starts the pinned SIRM-Core and SIRM-Studio services on a GitHub runner, executes the same levels 1–3 runner over loopback, and uploads `sirm-studio-h4-report.json` as the `sirm-studio-h4-report` workflow artifact.

The job is gated so ordinary pull requests do not incur the integration run. It can be enabled for this experiment by the hidden marker in its pull-request description, or started manually with the workflow-dispatch event. The pinned Studio commit and its pinned Core and ARITHION dependencies are recorded in the workflow itself.

