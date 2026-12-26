# SIRM evidence record and verification mark

## Purpose

The SIRM verification mark identifies a reproducible evidence record tied to a specific repository revision and verification run. It is an internal technical evidence mark, not a government quality mark, regulatory approval, independent certification, or guarantee that a product or theorem is universally correct.

The mark always carries an explicit evidence class. The class is part of the claim and must never be omitted from the machine-readable record or the linked verification page.

## Evidence classes

| Class | What the record establishes | What it does not establish |
|---|---|---|
| EXACT_COMPUTATION | A bounded finite operation was executed through the named exact-computation engine and returned the recorded exact value. | A universal theorem, correctness for all inputs, or correctness of an unverified implementation layer. |
| KERNEL_CHECKED | The supported proof object was accepted by the named primary kernel and independent verifier with an empty assumption context. | That arbitrary premises are true, or that the executable checker is formally verified unless separately established. |
| CONDITIONALLY_KERNEL_CHECKED | Both verification paths accepted the proof object while retaining its non-empty assumption context. | That its assumptions have been proved. |
| LEAN_BUILD_VERIFIED | The pinned Lean project built successfully at the recorded commit. | That every claim in the repository is formalized, or that non-Lean code is verified. |
| NUMERICALLY_REPRODUCED | The recorded finite numerical experiment was reproduced for the specified inputs and environment. | Exact arithmetic or a general mathematical proof. |

A record may contain multiple independent checks, but it must not promote a weaker evidence class to a stronger one.

## Record v1

A record binds:

- the repository and source commit;
- the exact claim scope, including parameters and finite levels;
- the SIRM-Studio, SIRM-Core and ARITHION versions/commits where applicable;
- the workflow run and report digest;
- the exact results and explicit evidence class;
- limitations and excluded interpretations.

The workflow produces a JSON evidence record, a raw computation report, and a GitHub artifact attestation. The attestation is produced with Sigstore through GitHub Actions. It authenticates the record's workflow provenance and binds the record bytes to that run; it does not independently validate the mathematical conclusion.

## First issued profile: Evgeny's H4 finite exact computation

The first profile checks the exact H4 trace-defect formula at Sierpiński-gasket levels 1–3 for the rational angle

\[
\cos(\theta/2)=4/5,\qquad \sin(\theta/2)=3/5.
\]

All values are in \(\mathbb{Q}(i)\). The record is issued only when:

1. SIRM-Studio and SIRM-Core report READY;
2. the expected pinned ARITHION version and commit are present;
3. levels 1, 2 and 3 are all present;
4. each reported non-commuting trace minus the commuting control equals the reported defect;
5. each exact defect equals the closed-form value.

The expected defects are \(-288/25\), \(-576/25\), and \(-288/5\), respectively.

**Evidence class:** EXACT_COMPUTATION.

This profile checks three finite instances at one exact angle. It does not re-prove the all-level, all-angle theorem. That universal theorem remains supported by its Lean formalization.

## Visual mark

The green SIRM VERIFIED mark is used only when the linked run has completed successfully and the corresponding evidence record and provenance attestation exist. Its second line must state the evidence class or a concise profile label. The badge links to the workflow history; it is not a substitute for the JSON record.

The repository's actual license remains stated in LICENSE and in the README text even when the header badge slot is used for an evidence mark.

## Future profiles

Phi-Genesis, RFT-Cosmology-Genesis and General Field Theory must receive separate profiles based on their own claims, parameter domains, pinned revisions, and evidence classes. A result in one repository must not automatically certify another.

A future SIRM-Security ML-DSA signature may be added as a second signature layer after key custody and independent verification procedures are specified. It will authenticate the record under the configured signing key; it will not change the mathematical evidence class.
