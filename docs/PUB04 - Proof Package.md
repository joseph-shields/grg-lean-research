# PUB04 — Positive Source-Pair Preparations for Separating Screened Field Responses

**Formal coverage:** 11 complete; 0 partial; 0 pending.

All current numbered results are Lean checked. Registered supporting claims
are tracked separately; unregistered examples and independent review
remain paper-level gates.

**Manuscript:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses]].

## Model and scope

The model uses the specified 240-root graph, a linear spatial field response and nonnegative source preparations. Lean checks the graph, its spectral projectors and kinetic factors.

Current authoritative working Proposition 2.1 (0.1g) states the concrete distributional point Green matrix and pointwise uniqueness only for a same-source difference that is globally continuous and decays to zero. Lean checks the point-source identity, screened sectors, weak harmonic mollifier and maximum-principle step, and pointwise matrix conclusion. The following global L¹ theorem is separate and concludes equality almost everywhere. Arbitrary distributional competitors and arbitrary pointwise representatives are outside those statements. The regular-source action variation has a separate compact-test Lean proof under explicit integrability conditions.

The source geometry, positive fixed-marginal preparations, sharp contrast, finite pinning and two-distance ideal response have checked proofs below. Experimental source realization and independent physical review remain open.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB04 - Spectral Green function proof]]
- [[PUB04 - Green admissibility and equality contracts]]
- [[PUB04 - Weak harmonic decay proof map]]
- [[PUB04 - Compact-test density bridge proof]]
- [[PUB04 - Tempered matrix-sector projection proof]]
- [[PUB04 - Balanced fixed-marginal sector filter proof]]
- [[PUB04 - General projector filter proof]]
- [[PUB04 - Unnumbered assertions inventory]]
- [[PUB04 - Class preparation and exact inverse proof]]
- [[PUB04 - Root intersection symmetry proof]]
- [[PUB04 - Individually pure preparations proof]]
- [[PUB04 - Largest cancelling contrast proof]]
- [[PUB04 - Spectral preservation under finite pinning proof]]
- [[PUB04 - Pinning endpoint profiles proof]]
- [[PUB04 - Single-defect eigenstate proof]]
- [[PUB04 - Amplitude drift rate proof]]
- [[PUB04 - Fixed-sector force proof]]
- [[PUB04 - Calibrated phase readout algebra]]
- [[PUB04 - Fixed finite-source range preservation proof]]
- [[PUB04 - Deterministic two-distance error bound proof]]
- [[PUB04 - Class allocation and covariance proof]]
- [[PUB04 - Preparation leakage bound proof]]
- [[PUB04 - Range residuals and kinetic extension proof]]

## Working edition PDFs

[[PUB04 - Working PDF and build evidence|Open the working PDFs and their build evidence]].
Its edition and proof status are stated on that page.

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 2.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 2.1 — Spectral Green function\|Spectral Green function]] | Lean checked |
| 3.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 3.1 — Balanced fixed-marginal sector filter\|Balanced fixed-marginal sector filter]] | Lean checked |
| 4.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 4.1 — Class preparation and exact inverse\|Class preparation and exact inverse]] | Lean checked |
| 4.2 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 4.2 — Individually pure preparations\|Individually pure preparations]] | Lean checked |
| 5.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 5.1 — Largest cancelling contrast\|Largest cancelling contrast]] | Lean checked |
| 6.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 6.1 — Spectral preservation under finite pinning\|Spectral preservation under finite pinning]] | Lean checked |
| 6.2 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 6.2 — Fixed finite-source range preservation\|Fixed finite-source range preservation]] | Lean checked |
| 6.3 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Corollary 6.3 — Deterministic two-distance error bound\|Deterministic two-distance error bound]] | Lean checked |
| 7.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 7.1 — Allocation for one sector and for all sectors\|Allocation for one sector and for all sectors]] | Lean checked |
| 8.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 8.1 — Preparation-leakage bound\|Preparation-leakage bound]] | Lean checked |
| 9.1 | [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 9.1 — Range residuals and a specified kinetic extension\|Range residuals and a specified kinetic extension]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 32 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB04-opt0.json`.

Fresh supplied-suite run: 32 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB04-opt1.json`.

## Supporting claims

[[PUB04 - Unnumbered assertions inventory|Source-line inventory]] links the checked supporting mathematics to the manuscript clauses.
[[PUB04 - Static action variation proof|The static quadratic action]] now has a compact-test variational proof for the exact displayed operator, with its integrability and source-regularity boundaries explicit.
[[PUB04 - Finite variance example audit|The printed R=0.2 variance example]] has a separate source-hashed high-precision calculation.
Physical source preparation, calibration and the distributional point-source Green statement remain distinct.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]] · [[Seven-paper language audit|Language audit]]
