# PUB01 — Number Ocean

**Formal coverage:** 11 complete; 0 partial; 0 pending.

All current numbered results are Lean checked. Registered supporting claims
are tracked separately; unregistered examples and independent review
remain paper-level gates.

**Manuscript:** [[PUB01 - Number Ocean]].

## Model and scope

Integer quotient–remainder updates with a declared base, modulus and canonical remainder. Future-state results use explicitly specified deterministic updates and readouts.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB01 - Supporting claim inventory]]
- [[PUB01 - Source sweep and verification claims]]
- [[PUB01 - Quotient and remainder proofs]]
- [[PUB01 - Canonical division and state distinction proof]]
- [[PUB01 - Word arithmetic and reflection proof]]
- [[PUB01 - Polynomial state-law proof]]
- [[PUB01 - State-law table and onset examples proof]]
- [[PUB01 - Prime-power transient proof]]
- [[PUB01 - Trajectory merging and image proof]]
- [[PUB01 - Unit-base shell cycles proof]]
- [[PUB01 - First-valid-step proof]]
- [[PUB01 - Component mirror synchronization proof]]
- [[PUB01 - Local mirror conditions and examples proof]]
- [[PUB01 - Normalized fraction and additive maps proof]]
- [[PUB01 - Affine and graph centralizers proof]]
- [[PUB01 - Unimodular pair transformations proof]]
- [[PUB01 - Word resolution and joint recovery proof]]
- [[PUB01 - Word bins and balance proof]]
- [[PUB01 - Word and joint reading examples proof]]
- [[PUB01 - Modulo 1553 orbit and language proof]]
- [[PUB01 - Finite word-history lift proof]]
- [[PUB01 - Encoding descent proof]]
- [[PUB01 - Finite partition-refinement proof]]
- [[PUB01 - Projected block graph proof]]
- [[PUB01 - Finite carrier word growth proof]]
- [[PUB01 - Future equivalence proof]]
- [[PUB01 - Carry transfer proof]]
- [[PUB01 - Signed carry and shift operator proof]]
- [[PUB01 - Modulo 89 carry example proof]]
- [[PUB01 - Binary 65 spectral mirror proof]]
- [[PUB01 - Periodic digit inverse and decimation proof]]
- [[PUB01 - Eventually periodic series and endpoint proof]]
- [[PUB01 - De Bruijn graph and binary examples proof]]
- [[PUB01 - Continuing prefixes and real values proof]]
- [[PUB01 - Invertible sliding-word transfer proof]]
- [[PUB01 - Quadratic carrier proofs]]
- [[PUB01 - Polynomial quotient proof]]
- [[PUB01 - Quadratic evaluation and scalar fibres proof]]
- [[PUB01 - Complementary roots and signed readings proof]]
- [[PUB01 - Dual recovery proof]]

## Working edition PDFs

[[PUB01 - Working PDF and build evidence|Open the working PDFs and their build evidence]].
Its edition and proof status are stated on that page.

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 1 | [[PUB01 - Number Ocean#Proposition 1 — State composition and quotient balance\|State composition and quotient balance]] | Lean checked |
| 2 | [[PUB01 - Number Ocean#Theorem 2 — Evaluation, normal form and state counts\|Evaluation, normal form and state counts]] | Lean checked |
| 3 | [[PUB01 - Number Ocean#Theorem 3 — First-valid-step criterion\|First-valid-step criterion]] | Lean checked |
| 4 | [[PUB01 - Number Ocean#Theorem 4 — Synchronization of component mirrors\|Synchronization of component mirrors]] | Lean checked |
| 5 | [[PUB01 - Number Ocean#Theorem 5 — Word resolution and joint recovery\|Word resolution and joint recovery]] | Lean checked |
| 6 | [[PUB01 - Number Ocean#Theorem 6 — Coarsest future-sufficient state\|Coarsest future-sufficient state]] | Lean checked |
| 7 | [[PUB01 - Number Ocean#Corollary 7 — Determinism of the projected block graph\|Determinism of the projected block graph]] | Lean checked |
| 8 | [[PUB01 - Number Ocean#Theorem 8 — Carry-to-digit transfer\|Carry-to-digit transfer]] | Lean checked |
| 9 | [[PUB01 - Number Ocean#Theorem 9 — Invertible sliding-word transfer\|Invertible sliding-word transfer]] | Lean checked |
| 10 | [[PUB01 - Number Ocean#Proposition 10 — Continuation by multiplication\|Continuation by multiplication]] | Lean checked |
| 11 | [[PUB01 - Number Ocean#Theorem 11 — Dual recovery and triangular repair\|Dual recovery and triangular repair]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 9 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB01-opt0.json`.

Fresh supplied-suite run: 9 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB01-opt1.json`.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]] · [[Seven-paper language audit|Language audit]]
