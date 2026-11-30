# PUB06 — Quadrupole Recovery from Orbital Precession

**Formal coverage:** 10 complete; 0 partial; 0 pending.

All numbered results are Lean checked. Supporting claims, examples,
algorithms and independent review remain separate paper-level gates.

**Manuscript:** [[PUB06 - Quadrupole Recovery from Orbital Precession]].

## Model and scope

A fixed leading stationary quadrupole with separated, normalised secular readings. Noise, calibration and nuisance assumptions are stated for each statistical result.

The manuscript gives the full definitions. Each result retains its own hypotheses.

## Readable proof explanations

- [[PUB06 - Normalized secular channels proof]]
- [[PUB06 - Positive-source realization proof]]
- [[PUB06 - Plane-turn null space proof]]
- [[PUB06 - Two full orbital readings proof]]
- [[PUB06 - Two-orbit sensitivity proof]]
- [[PUB06 - Isotropic plane-turn reconstruction proof]]
- [[PUB06 - Orbit-record erasure proof]]
- [[PUB06 - Triple orientation classes proof]]
- [[PUB06 - Matched orientation separation proof]]
- [[PUB06 - Nuisance removal and rank proof]]
- [[PUB06 - Calibration and reconstruction error proof]]

## Results

| Result | Statement | Formal proof |
| --- | --- | --- |
| 2.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 2.1 — Normalized secular channels\|Normalized secular channels]] | Lean checked |
| 2.2 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Lemma 2.2 — Positive-source realization\|Positive-source realization]] | Lean checked |
| 3.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 3.1 — Exact plane-turn null space\|Exact plane-turn null space]] | Lean checked |
| 4.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 4.1 — Two full orbital readings\|Two full orbital readings]] | Lean checked |
| 4.2 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 4.2 — Exact two-orbit sensitivity\|Exact two-orbit sensitivity]] | Lean checked |
| 5.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 5.1 — Isotropic plane-turn reconstruction\|Isotropic plane-turn reconstruction]] | Lean checked |
| 5.2 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Corollary 5.2 — Exact erasure boundary and stability\|Exact erasure boundary and stability]] | Lean checked |
| 6.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 6.1 — Separation by paired orientation\|Separation by paired orientation]] | Lean checked |
| 7.1 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 7.1 — Identifiability after nuisance removal\|Identifiability after nuisance removal]] | Lean checked |
| 7.2 | [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 7.2 — Calibration and reconstruction error\|Calibration and reconstruction error]] | Lean checked |

## Inspecting the formal proofs

Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.
Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.

## Computational evidence

Fresh supplied-suite run: 34 methods passed; Python optimization 0.
Receipt: `verification/computations/PUB06-opt0.json`.

Fresh supplied-suite run: 34 methods passed; Python optimization 1.
Receipt: `verification/computations/PUB06-opt1.json`.

The supplied source package includes mathematical checks and archived execution records.
Fresh checks must state the input domain, method, environment and result. Exact certificates,
certified bounds and numerical simulations receive distinct evidence labels.

## Navigation

[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]]
