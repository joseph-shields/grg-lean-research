# PUB03 — Tidal Reconstruction from Distance Histories

**Formal coverage:** 11 complete; 0 partial; 0 pending.

All current numbered results are Lean checked. Registered supporting claims
are tracked separately; unregistered examples and independent review
remain paper-level gates.

**Manuscript:** [[PUB03 - Tidal Reconstruction from Distance Histories]].

## Model and scope

A twice differentiable positive-definite Gram history and a constant skew relative-motion record on the stated interval. The reconstruction concerns invertible Jacobi motions.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB03 - Conserved motion pairing proof]]
- [[PUB03 - Complete inverse proof]]
- [[PUB03 - Motion ambiguity proof]]
- [[PUB03 - Material tide and spectrum proof]]
- [[PUB03 - Covariance proof]]
- [[PUB03 - Sharp trace minimum proof]]
- [[PUB03 - Equal shapes and tidal focusing proof]]
- [[PUB03 - Reversed rotation proof]]
- [[PUB03 - Local Lorentzian realization proof]]
- [[PUB03 - One-channel perturbation bounds proof]]
- [[PUB03 - Simultaneous-data spectral bound proof]]
- [[PUB03 - Finite sampling and stability proof]]

## Working edition PDFs

[[PUB03 - Working PDF and build evidence|Open the working PDFs and their build evidence]].
Its edition and proof status are stated on that page.

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 3.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Lemma 3.1 — Conserved relative-motion pairing\|Conserved relative-motion pairing]] | Lean checked |
| 3.2 | [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 3.2 — Complete inverse from shape and a constant skew record\|Complete inverse from shape and a constant skew record]] | Lean checked |
| 3.3 | [[PUB03 - Tidal Reconstruction from Distance Histories#Corollary 3.3 — Exact remaining motion ambiguity\|Exact remaining motion ambiguity]] | Lean checked |
| 4.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 4.1 — Material tidal form\|Material tidal form]] | Lean checked |
| 4.2 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 4.2 — Constant basis and scale covariance\|Constant basis and scale covariance]] | Lean checked |
| 5.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 5.1 — Sharp trace minimum\|Sharp trace minimum]] | Lean checked |
| 6.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 6.1 — Equal shapes, distinct tidal focusing\|Equal shapes, distinct tidal focusing]] | Lean checked |
| 6.2 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 6.2 — Local realization of the reconstructed operator\|Local realization of the reconstructed operator]] | Lean checked |
| 8.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 8.1 — Two useful one-channel bounds\|Two useful one-channel bounds]] | Lean checked |
| 8.2 | [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 8.2 — Simultaneous-data spectral bound\|Simultaneous-data spectral bound]] | Lean checked |
| 9.1 | [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 9.1 — Finite-sample ambiguity and lack of distance-only stability\|Finite-sample ambiguity and lack of distance-only stability]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 30 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB03-opt0.json`.

Fresh supplied-suite run: 30 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB03-opt1.json`.

## Supporting claims

[[PUB03 - Supporting claims and evidence|Supporting claim map]] records 11 source-bound,
Lean-checked supporting claims outside the eleven numbered results.
[[PUB03 - Unnumbered assertions inventory|Source-line inventory]] separates the other mathematical clauses, calculated figures and physical premises.
The three saved calculated figures have distinct source-hashed finite audits;
paper-level review is still open.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]] · [[Seven-paper language audit|Language audit]]
