# PUB05 — supporting claims and evidence

**Status:** All ten numbered results are Lean checked. This expanded supporting inventory contains fourteen registered PUB05 claims: fourteen checked. The [[PUB05 - Unnumbered assertions inventory|source-line inventory]] now marks both previously open exact printed instances checked; finite computations and external premises retain their own evidence labels. The dated companion 0.1d describes the eight claims registered when it was issued.

[[PUB05 - Proof Package|Numbered result index]] · [[PUB05 - Product stationarity and singlet preparation proof|Physical preparation proof]] · [[Proof standard|Evidence labels]].

## Registered mathematical obligations

| Source location | Supporting claim | Current evidence | Next obligation |
|---|---|---|---|
| Paper after Theorem 5.1, line 209 | Fewer than fifteen scalar linear means cannot distinguish every physical state | Lean checked: `PUB05/SCALAR-LOWER-BOUND`; positive physical neighborhood witnesses and arbitrary linear-map kernel | Retain the model and linear-readout scope |
| Paper line 55 | Singlet and triplet swap sectors have energies $-3A/4$ and $A/4$ under the specified exchange Hamiltonian | Lean checked: `PUB05/SWAP-SECTOR-ENERGIES`; every swap eigenvector has the printed scalar Hamiltonian eigenvalue | [[PUB05 - Swap-sector energies proof\|Effective physical $A$ remains an input]] |
| Paper lines 24–39; Figure 1 | The exact $1/5$ mixed-state pair is physical, shares zero first-three histories and separates under the fourth preparation | Lean checked: `PUB05/OPENING-MIXED-PAIR`; two positive trace-one matrices and all eight actual unitary-prepared vector histories; all 241 saved CSV rows pass finite formula check | [[PUB05 - Opening mixed-state pair proof\|Read the source-bound proof and calculation scope]] |
| Paper line 104 | The normalized $\lvert01\rangle\pm i\lvert10\rangle$ pair has equal marginals, energy and singlet/triplet populations but opposite readouts | Lean checked: `PUB05/PURE-COMPLEX-PHASE-PAIR`; source kets, rank-one densities, $-A/4$, half sector populations, both physical first-spin histories and conserved total $z$ | [[PUB05 - Pure complex-phase pair proof\|Read the exact source instance]] |
| Paper line 72 | Every nonzero traceless Hermitian $D$ has two distinct positive trace-one states $(I_4\pm\epsilon D)/4$ for $0<\epsilon<\|D\|_2^{-1}$ | Lean checked: `PUB05/HERMITIAN-POSITIVITY-RADIUS`; the norm is the Hilbert-space operator norm | [[PUB05 - Hermitian positivity radius proof\|Read the exact radius and scope]] |
| Paper line 148 | Identity plus coordinate $x,y,z$ half-turns leaves the diagonal correlation sector hidden and has rank twelve | Lean checked: `PUB05/COORDINATE-HALF-TURN-RANK`; exact rotations, three-dimensional kernel, rank and full-history equivalence | [[PUB05 - Coordinate half-turn rank proof\|Read the source endpoint]] |
| Paper lines 369–370 | Identical products lie in the triplet and their density is stationary under the source Hamiltonian | Lean checked: `PUB05/PRODUCT-STATIONARITY`; exact swap vector/density identities, normalization and actual Hamiltonian exponential | None for the registered statement |
| Paper lines 254–258 | Opposite-phase prepared histories isolate the oriented correlation without marginal subtraction | Lean checked: `PUB05/OPPOSITE-PHASE-CONTRAST`; exact all-component identity for the same preparation and input | [[PUB05 - Opposite-phase contrast proof\|Retain the extra-copy and coherence-cost scope]] |
| Paper lines 370–375 | Local z rotation gives the stated singlet overlap/weight, half-turn and golden specialization | Lean checked: `PUB05/SINGLET-EXAMPLE`; actual physical density/projector, both formula forms and a rational decimal interval | None for the registered mathematical example |
| Paper lines 303–315; supplement bounded-outcome proof | Fifteen independent means admit the stated simultaneous confidence bound and projected radius | Lean checked: `PUB05/CONFIDENCE`; exact finite PMF/product measure, binary tails, union event and data-only projected radius | Retain the ideal independent-shot and mathematical-projection scope |
| Paper lines 290–301 | Projecting Hermitian eigenvalues onto the probability simplex implements the Frobenius-nearest physical projection | Lean checked within the 0.1c declared contract: `PUB05/SPECTRAL-PROJECTION-ALGORITHM`; exact algorithm, universal checker, nine exact-Hermitian and three input-tolerance runtime certificates are Lean checked; failures retained | Retain exact/quantitative scope; no unrestricted producer/backend success claim |
| Paper line 364; supplement line 65 | A model-column shift can remain physical and evade the residual | Lean checked: `PUB05/PHYSICAL-RESIDUAL-BLIND-SPOT`; explicit physical ball and all-interior neighborhood with distinct physical states/means and identical residuals | Retain the ideal measurement-model scope |
| Supplement result table, line 33 | Every deletion of one scalar row leaves rank fourteen | Lean checked: `PUB05/ROW-DELETION-RANK`; right inverse for every labeled deletion, rank fourteen, kernel dimension one and physical noninjectivity | None for the registered statement |
| Supplement lines 109–124 | The displayed integer allocation totals 30,000 and has the printed risk comparison | Lean checked: `PUB05/ALLOCATION-NUMERICS`; positive counts, exact total, exact integer/equal risk and certified continuous decimal intervals | Retain raw quadratic-risk and continuous-relaxation scope; no exact integer-optimality claim |

## What is already covered by numbered proofs

The physical Pauli decoder, unitary quarter-turn histories, exact matrix inverse and determinant, sensitivity spectrum, error bounds, convex physical projection, independent-shot covariance, continuous allocation optimum and residual linear consistency all have source correspondence in the ten numbered proof packages.

The general fifteen-scalar lower bound and the preparation example are additional mathematical claims. The confidence event and projected radius now have a complete finite-probability proof. [[PUB05 - Spectral simplex projection proof|The spectral proof]] establishes the unconditional mathematical nearest-state algorithm, including its sorting construction and exact source-operation model. The working edition states the checked certified-admission contract.

## Confidence proof

The confidence claim requires equal positive integer shot counts, $0<\delta<1$, identical physical inputs, ideal controls and independent shots within and across configurations. The explicit binary product law supplies the probability space.

[[PUB05 - Finite-shot confidence proof|The complete Lean proof]] derives the binary tails, fifteen-event union bound, exact source epsilon specialization and the projected radius. The genuine probability measure is bound to the existing finite shot masses and expectations. The chosen projection depends only on raw observed data; the checked exact spectral algorithm and numerical admission retain separate stated scopes.

## Numerical and source evidence

[[PUB05 - Physical residual blind spot proof|The physical blind-spot proof]] gives a sufficient Euclidean radius $1/15$ around the maximally mixed state and the general interior-state theorem. Positivity is proved; the mean vectors differ while their residuals agree.

[[PUB05 - Single-row deletion rank proof|The row-deletion proof]] constructs an exact right inverse for every retained fourteen-row map. Its rank is fourteen and distinct physical states can share all retained means.

The supplied normal and optimized computational receipts live in `verification/computations/PUB05-opt0.json` and `PUB05-opt1.json`. Their input domains and methods remain part of their scope. The exact source-design/residual correspondence has a separate receipt, `PUB05-consistency-exact-binding.json`.

The preparation decimal and allocation example now have kernel-checked rational intervals. [[PUB05 - Allocation numerical certificates proof|The allocation certificate]] also proves the exact 30,000-shot total, connects the risks to the physical shot model, and certifies the 3.35% comparison. Its table transcription is checked against the frozen source and exact inverse CSV in the full verifier. A finite simulation does not discharge an unrestricted concentration theorem.

[[PUB05 - Numerical projection certificates proof|The projection certificate]] preserves an observed exact trace-one failure of the numerical return while proving its Frobenius error below $10^{-15}$ for that specific input. The full verifier freshly binds the runtime values to the kernel-checked witness. The working numerical contract preserves that failure and states the certified bounds.

[[PUB05 - Runtime projection certificate proof|The runtime certificates]] add a universally proved rational checker and nine kernel-checked source runs, including dense complex and boundary-rank cases. Each recorded original return has Frobenius error at most $10^{-6}$ and an exactly physical candidate. Fresh source recomputation matches the checked certificate files.

[[PUB05 - Hermitian input tolerance proof|The tolerance proof]] establishes the target for arbitrary complex input, exact Hermitian-part/input-defect binding and three further source-accepted runtime certificates. Source and certificate-budget rejections remain visible; the 0.1c working numerical wording now matches that contract.

## Remaining paper review

This map tracks the presently registered mathematical obligations. The [[PUB05 - Unnumbered assertions inventory|source-line inventory]] identifies printed instances not yet checked in Lean. Literature attributions, inherited provenance, independent review, physical validation and full-page Obsidian QA remain separate work. Original archives and the pre-edit checkpoint are preserved; `sources/PUB05/source/` contains the tracked working edition with recorded source correspondence.
