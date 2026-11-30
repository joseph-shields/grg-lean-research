# PUB05 — unnumbered assertions inventory

**Scope:** source-line review of the current working paper 0.1c and companion 0.1d. The paper source SHA-256 is `27052c1d1d5bdf0cbd61f8ce1df201f1ec7e7036d1070b46e18de8ab17927b24`; the companion source SHA-256 is `e8aeacce83bab4beb74c17fe3251a7df6a62d94c44be4d45b20655f188932317`. Line numbers refer to `sources/PUB05/source/paper.tex` and `source/supplement.tex`. The ten numbered results have their own [[PUB05 - Proof Package|registry]]. This page tracks mathematical statements and evidence-bearing examples outside those result headings.

**Labels:** **Checked** means the stated claim is bound to a named Lean proof under its assumptions. **Partly checked** means a general theorem covers the mechanism but the printed instance or literal bound has not been formally identified. **Open Lean** is a new exact proof obligation. **Computed** means only a finite computation or certificate supports the stated numerical value. **External** requires physical input, historical provenance or specialist review rather than a Lean theorem.

## Exact printed examples

The previously open positivity radius (paper line 72) and coordinate half-turn rank endpoint (line 148) are now Lean checked. Finite calculations and external premises keep separate evidence labels below.

The source map below keeps the claims already checked, finite calculations and external premises distinct.

## Paper source map

### Paper 24–38; opening figure

**Assertion.** The specific $\epsilon=1/5$ mixed-state pair is positive, has identical identity/$x$/$y$ histories, and gives opposite $z$ signals $\pm\epsilon\sin\tau$.

**Evidence and next action.** **Checked** as `PUB05/OPENING-MIXED-PAIR`. [[PUB05 - Opening mixed-state pair proof|The exact Lean proof]] identifies both printed Pauli states, positivity, trace, marginals and all eight actual unitary-prepared histories. A separate 241-row check binds the saved figure CSV to the analytic $\pm\sin\tau/5$ formula within its declared floating tolerance. The figure is a calculated illustration, not measurement evidence.

### Paper 49–61

**Assertion.** Pauli-pair sum, swap Hamiltonian, singlet/triplet energies, partial-swap evolution and hydrogen interpretation.

**Evidence and next action.** **Checked** for the Pauli/swap and evolution identities in [[PUB05 - Free first-spin readout class proof|the free-readout proof]] and for both printed eigenvalues in [[PUB05 - Swap-sector energies proof|the swap-sector proof]]. A realized hydrogen effective coupling, selective controls and negligible fields/dissipation are **external** premises.

### Paper 63–74

**Assertion.** Every positive trace-one $4\times4$ input has unique real Bloch coordinates; positive states surround the maximally mixed state; the printed $\|D\|_2^{-1}$ perturbation radius.

**Evidence and next action.** **Checked.** [[PUB05 - Free first-spin readout class proof|Bloch completeness]] establishes the full-coordinate model. `PUB05/HERMITIAN-POSITIVITY-RADIUS` proves the literal strict inverse operator-norm bound for every nonzero traceless Hermitian matrix, including positivity, trace one and distinctness of both printed states. [[PUB05 - Hermitian positivity radius proof|Read the exact proof and assumptions]].

### Paper 76–101

**Assertion.** The free-history equation, its three-phase inverse and six-dimensional symmetric kernel.

**Evidence and next action.** **Checked** within Proposition 3.1, including the actual Hamiltonian-to-history bridge and physical-state equivalence.

### Paper 104

**Assertion.** The pure pair $(\lvert01\rangle\pm i\lvert10\rangle)/\sqrt2$ has equal marginals, energy and singlet/triplet populations but opposite $\sin\tau$ readouts.

**Evidence and next action.** **Checked** as `PUB05/PURE-COMPLEX-PHASE-PAIR`. [[PUB05 - Pure complex-phase pair proof|The exact Lean proof]] binds the normalized kets and pure densities, equal maximally mixed marginals, mean energy $-A/4$, half singlet/triplet populations, opposite actual first-spin histories, and conserved zero total $z$ polarization with opposite second-spin signals.

### Paper 106–148

**Assertion.** Prepared-history formula, universal three-setting obstruction, four-setting sufficiency and rank ladder $9,12,14,15$. The coordinate half-turn illustration has rank twelve.

**Evidence and next action.** **Checked** for the general theorem, physical witnesses and quarter-turn rank ladder in [[PUB05 - Four pre-rotations proof|the preparation proof]]. The separate `PUB05/COORDINATE-HALF-TURN-RANK` [[PUB05 - Coordinate half-turn rank proof|exact endpoint proof]] identifies all three coordinate $\pi$ rotations, the three-dimensional diagonal kernel, rank twelve and full-history equivalence.

### Paper 150–207; schedule table

**Assertion.** Fifteen ordered means, contrast subtractions, component inverse, determinant and inverse Frobenius norm.

**Evidence and next action.** **Checked** in [[PUB05 - Explicit fifteen-mean inverse proof|the finite-schedule proof]], including the source matrix and exact rational inverse. The table is part of the source binding; changing row order changes the formulas.

### Paper 209

**Assertion.** Fewer than fifteen scalar linear means cannot distinguish all physical states; condition number is approximately $9.3191$.

**Evidence and next action.** **Checked** for the universal linear lower bound as `PUB05/SCALAR-LOWER-BOUND`. The printed decimal is now **Lean checked** as `PUB05/CONDITION-NUMBER`: [[PUB05 - Condition number certificate|the source-bound proof]] establishes $(9.31905,9.31915)$ using exact rational Gram certificates, Rayleigh witnesses, real positive-semidefinite bounds and the actual operator norm. An independent exact rational computation checks the 225 source-matrix entries and the endpoint arithmetic. Four-decimal rounding gives $9.3191$.

### Paper 211–252

**Assertion.** Angle identity, common-angle spectrum and restricted orthogonal-axis optimum.

**Evidence and next action.** **Checked** by Lemma 4.1, Proposition 6.1 and Corollary 6.2. The optimum uses Frobenius input and unweighted nine-contrast output, not total shot risk. Figure samples are finite calculations.

### Paper 254–258

**Assertion.** Two opposite exchange phases cancel the marginal contribution and isolate $\mathfrak c(RT)$.

**Evidence and next action.** **Checked** as `PUB05/OPPOSITE-PHASE-CONTRAST` in [[PUB05 - Opposite-phase contrast proof|the exact Lean proof]]. Additional copies, longer evolution and different noise/coherence costs remain explicit assumptions, not consequences of the identity.

### Paper 261–301

**Assertion.** Least singular value, deterministic calibration inequality, physical projection and quantitative numerical certificate.

**Evidence and next action.** **Checked** for the mathematical inequalities and universal certificate-soundness theorems in [[PUB05 - Calibration error bound proof|the calibration proof]], [[PUB05 - Physical projection proof|projection proof]] and [[PUB05 - Numerical projection certificates proof|certificate proof]]. The singular-value decimal is a separate numerical cross-check. Runtime successes are finite admitted cases, not universal backend correctness.

### Paper 303–315

**Assertion.** Independent binary-shot covariance, simultaneous confidence event and exact projected radius.

**Evidence and next action.** **Checked** for the ideal finite product experiment in [[PUB05 - Minimax allocation proof|covariance]] and [[PUB05 - Finite-shot confidence proof|confidence]]. Detector drift, correlated shots and conditional coverage after numerical admission are outside those proofs.

### Paper 317–340

**Assertion.** Continuous fixed-inverse minimax allocation, exact weights, $30{,}000$-shot rounded example and $3.35\%$ comparison.

**Evidence and next action.** **Checked** for the universal continuous theorem and source-bound rational example in [[PUB05 - Minimax allocation proof|allocation]] and [[PUB05 - Allocation numerical certificates proof|numerical certificates]]. Exact integer optimality is not claimed.

### Paper 342–364

**Assertion.** Three scalar consistency relations; a physical model-column shift can evade their residual; plotted calibration perturbation.

**Evidence and next action.** **Checked** for linear rank/kernel/covariance and the physical interior blind spot in [[PUB05 - Linear consistency and residual covariance proof|consistency]] and [[PUB05 - Physical residual blind spot proof|blind spot]]. The plotted calibration curve is a **computed** model case, with actual pulse operators an **external** input.

### Paper 366–377

**Assertion.** Identical products are stationary in the triplet, and one local $z$ rotation gives the singlet weight and project decimal.

**Evidence and next action.** **Checked** in [[PUB05 - Product stationarity and singlet preparation proof|the physical preparation proof]]. This is a separate example, not a premise for tomography or an atomic-frequency prediction.

### Paper 379–387

**Assertion.** Python method counts and largest finite residuals; no laboratory or universal-control claim.

**Evidence and next action.** **Provenance**, not Lean proof of an unrestricted statement. The dated computational receipts and source hashes carry these finite counts. Independent experimental validation remains **external**.

## Companion source map

### Companion 41–55

**Assertion.** Positive $x,y,z$ quarter-turn matrices, signs, rational measurement matrix, inverse and determinant order.

**Evidence and next action.** **Checked** for the spin unitaries, Bloch rotations and exact schedule in [[PUB05 - Four pre-rotations proof|preparation]] and [[PUB05 - Explicit fifteen-mean inverse proof|inverse]]. The separate CSV generator is computational provenance.

### Companion 56–68

**Assertion.** Printed three scalar residual equations and the Frobenius normalization behind the sensitivity spectrum.

**Evidence and next action.** **Checked** for the exact consistency matrix and orthonormal basis in [[PUB05 - Linear consistency and residual covariance proof|residual proof]] and [[PUB05 - Common-angle sensitivity spectrum proof|spectrum proof]]. Null residual alone does not prove physicality.

### Companion 70–106

**Assertion.** Binary covariance, exact projection algorithm, twelve admitted runtime cases and the direct bounded-outcome derivation.

**Evidence and next action.** **Checked** for the mathematical probability, projection and certificate-soundness contracts in [[PUB05 - Finite-shot confidence proof|confidence]], [[PUB05 - Spectral simplex projection proof|spectral algorithm]] and [[PUB05 - Runtime projection certificate proof|runtime certificates]]. Twelve successes and retained failures are finite observations; no universal numerical-producer guarantee.

### Companion 108–129

**Assertion.** Allocation table, exact shot total, three risk values and allocation plot.

**Evidence and next action.** **Checked** for exact table transcription, total and certified risk comparison in [[PUB05 - Allocation numerical certificates proof|allocation certificates]]. The plot remains a calculated design illustration.

### Companion 131–194

**Assertion.** Prior-work comparison, archived 32-method runs, eighteen inherited replays, build/figure provenance and publication boundary.

**Evidence and next action.** **External/provenance.** This review does not turn literature priority, laboratory performance or a dated run into a Lean theorem. The archived receipts retain their own dates; independent specialist comparison and physical validation are open.

## Remaining review gates

The previously listed exact instances and the line-209 condition-number interval are checked in the live registry. Finite figure calculations retain source-hashed computational receipts; the condition-number receipt is an independent check of its Lean theorem. Independent literature comparison, physical calibration/validation and full native Obsidian visual QA remain open. The dated 0.1d companion's eight-supporting count records its issue state; the current PUB05 registry has fifteen checked supporting entries.
