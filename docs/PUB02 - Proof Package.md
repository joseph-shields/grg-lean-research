# PUB02 — Scheduled Scalar Recovery and Error Correction for Modular Recurrences

**Formal coverage:** 11 complete; 0 partial; 0 pending.

All current numbered results are Lean checked. Registered supporting claims
are tracked separately; unregistered examples and independent review
remain paper-level gates.

**Manuscript:** [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences]].

## Model and scope

A two-register modular recurrence, a fixed scalar sensor and known acquisition times. Substitution and erasure budgets are integer counts.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB02 - Recurrence and sampling proof]]
- [[PUB02 - Scheduled recovery proof]]
- [[PUB02 - Fast doubling implementation proof]]
- [[PUB02 - Labelled schedule and replay proof]]
- [[PUB02 - Bezout loop implementation proof]]
- [[PUB02 - Validated exact recovery wrapper proof]]
- [[PUB02 - Exact recovery control-flow audit]]
- [[PUB02 - Exact recovery outcome proof]]
- [[PUB02 - Typed input validation proof]]
- [[PUB02 - Sorted labelled recovery bridge proof]]
- [[PUB02 - Distance helper rank search proof]]
- [[PUB02 - Distance bucket and witness proof]]
- [[PUB02 - Trial division implementation proof]]
- [[PUB02 - Optimal distance runner proof]]
- [[PUB02 - Lag reduction proof]]
- [[PUB02 - Sensor recovery proof]]
- [[PUB02 - Sampling directions proof]]
- [[PUB02 - Prime support reduction proof]]
- [[PUB02 - State separation proof]]
- [[PUB02 - Prime powers and separation proof]]
- [[PUB02 - Optimal schedule proof]]
- [[PUB02 - Optimal schedule characterization proof]]
- [[PUB02 - Damage correction proof]]
- [[PUB02 - Complete period table proof]]
- [[PUB02 - Decoder contract proof]]
- [[PUB02 - Symbol rate proof]]

## Working edition PDFs

[[PUB02 - Working PDF and build evidence|Open the working PDFs and their build evidence]].
Its edition and proof status are stated on that page.

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 2.1 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Lemma 2.1 — Recurrence and sampling identities\|Recurrence and sampling identities]] | Lean checked |
| 2.2 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Theorem 2.2 — Scheduled fibres and recovery\|Scheduled fibres and recovery]] | Lean checked |
| 2.3 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Corollary 2.3 — One lag controls the fibre\|One lag controls the fibre]] | Lean checked |
| 3.1 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Proposition 3.1 — Sensor obstruction and coordinate equivalence\|Sensor obstruction and coordinate equivalence]] | Lean checked |
| 4.1 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Lemma 4.1 — Sampling directions over a prime field\|Sampling directions over a prime field]] | Lean checked |
| 4.2 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Lemma 4.2 — Reduction of minimum support to primes\|Reduction of minimum support to primes]] | Lean checked |
| 4.3 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Theorem 4.3 — Schedule-dependent state separation\|Schedule-dependent state separation]] | Lean checked |
| 4.4 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Corollary 4.4 — Prime powers affect counts, not the weakest separation\|Prime powers affect counts, not the weakest separation]] | Lean checked |
| 5.1 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Theorem 5.1 — Optimal worst-case schedule\|Optimal worst-case schedule]] | Lean checked |
| 5.2 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Corollary 5.2 — Characterization of all optimal schedules\|Characterization of all optimal schedules]] | Lean checked |
| 5.3 | [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences#Theorem 5.3 — Sharp substitution-and-erasure guarantee\|Sharp substitution-and-erasure guarantee]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 26 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB02-opt0.json`.

Fresh supplied-suite run: 26 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB02-opt1.json`.

## Supporting claims

[[PUB02 - Supporting claims and evidence|Claim-by-claim evidence map]] tracks the worked examples,
algorithm statements and checks outside the eleven numbered results.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]] · [[Seven-paper language audit|Language audit]]
