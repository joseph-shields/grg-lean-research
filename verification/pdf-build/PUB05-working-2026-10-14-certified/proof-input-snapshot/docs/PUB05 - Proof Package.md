# PUB05 — Two-Spin State Reconstruction from One-Spin Readout

**Formal coverage:** 10 complete; 0 partial; 0 pending.

All numbered results are Lean checked. Supporting claims, examples,
algorithms and independent review remain separate paper-level gates.

**Manuscript:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout]].

## Model and scope

Positive unit-trace two-qubit states, known isotropic exchange, fixed first-spin pre-rotations and repeated-copy first-spin readout. Each minimum and bound uses this measurement contract.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB05 - Free first-spin readout class proof]]
- [[PUB05 - Angle-resolved hidden direction proof]]
- [[PUB05 - Four pre-rotations proof]]
- [[PUB05 - Explicit fifteen-mean inverse proof]]
- [[PUB05 - Common-angle sensitivity spectrum proof]]
- [[PUB05 - Orthogonal-axis sensitivity optimum proof]]
- [[PUB05 - Calibration error bound proof]]
- [[PUB05 - Physical projection proof]]
- [[PUB05 - Minimax allocation proof]]
- [[PUB05 - Linear consistency and residual covariance proof]]
- [[PUB05 - Product stationarity and singlet preparation proof]]
- [[PUB05 - Finite-shot confidence proof]]
- [[PUB05 - Physical residual blind spot proof]]
- [[PUB05 - Single-row deletion rank proof]]
- [[PUB05 - Allocation numerical certificates proof]]
- [[PUB05 - Spectral simplex projection proof]]
- [[PUB05 - Numerical projection certificates proof]]
- [[PUB05 - Runtime projection certificate proof]]
- [[PUB05 - Hermitian input tolerance proof]]

## Working edition PDFs

[[PUB05 - Working PDF and build evidence|Open the working PDFs and their build evidence]].
Its edition and proof status are stated on that page.

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 3.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 3.1 — Complete free-readout class\|Complete free-readout class]] | Lean checked |
| 4.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Lemma 4.1 — An angle-resolved hidden direction\|An angle-resolved hidden direction]] | Lean checked |
| 4.2 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Theorem 4.2 — Four pre-rotations are necessary and sufficient\|Four pre-rotations are necessary and sufficient]] | Lean checked |
| 5.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Theorem 5.1 — Explicit state inverse\|Explicit state inverse]] | Lean checked |
| 6.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 6.1 — Exact common-angle spectrum\|Exact common-angle spectrum]] | Lean checked |
| 6.2 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Corollary 6.2 — Orthogonal-axis weakest-sensitivity optimum\|Orthogonal-axis weakest-sensitivity optimum]] | Lean checked |
| 7.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Theorem 7.1 — Readout and control-matrix error bound\|Readout and control-matrix error bound]] | Lean checked |
| 7.2 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Corollary 7.2 — Positivity without enlarging the Frobenius guarantee\|Positivity without enlarging the Frobenius guarantee]] | Lean checked |
| 7.3 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 7.3 — Minimax allocation for the fixed linear inverse\|Minimax allocation for the fixed linear inverse]] | Lean checked |
| 8.1 | [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 8.1 — Complete linear consistency relations\|Complete linear consistency relations]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 32 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB05-opt0.json`.

Fresh supplied-suite run: 32 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB05-opt1.json`.

## Supporting claims

[[PUB05 - Explicit fifteen-mean inverse proof#Supporting claim: why fifteen scalar means are necessary|Fifteen scalar linear-mean lower bound]] is Lean checked separately from Theorem 5.1.

[[PUB05 - Supporting claims and evidence|Expanded supporting-claim map]] tracks the checked preparation, confidence, physical residual-neighborhood, deletion-rank and allocation certificates
and the checked exact spectral algorithm with its quantitative numerical-admission contract.
Source and supplement review remains open beyond the ten numbered results.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]]
