---
title: "Two-Spin State Reconstruction from One-Spin Readout — Verification Supplement"
paper_id: PUB05
author: Joseph Shields
version: "0.1d"
date: 2026-10-17
content_type: verification-supplement
status: proof-aligned-working
tags: [continuance, scientific-paper, pub05, verification]
---

# Two-Spin State Reconstruction from One-Spin Readout — Verification Supplement

> [!info] Current matched supplement
> [[PUB05 - Working PDF and build evidence|Open the proof-aligned working supplement and its parent PDF]]

This companion records the proof-to-source map, exact acquisition convention, statistical assumptions and executed checks for the parent paper. Numbered mathematical results and registered supporting statements are linked to Lean declarations and verification receipts. Numerical certificate admission, physical validation and external review have distinct scopes. The parent contains the essential hypotheses and physical limitations. This supplement has separate section numbering.

**Parent PDF SHA-256**

`b30fe0d03c0b6f2efc1ce3ebd83585a05a27453bcb98c8140ef91846a2384df8`

The matched working parent, source and bibliography hashes, build commands and timestamps are recorded in [[PUB05 - Working PDF and build evidence|the working-edition manifest]]. Original `audit/` records remain evidence of the archived edition. PDF metadata can change on rebuild; this companion is bound to the actual rebuilt parent.

## What the paper contributes and what it inherits

The input is a two-qubit density matrix and a specified isotropic exchange Hamiltonian. The resources are fixed rotations on the first spin before each free interval and first-spin binary readouts on repeated copies. A preparation count is not a count of shots, final detector axes or arbitrary control waveforms.

The predecessor Pass06 note already contains the free-readout classification, four-setting obstruction, finite inverse and the product-state preparation identity [[#^ref-shieldsPass06|Shields (2026), Sections 2--6]]. This paper develops those results into one self-contained protocol and adds an angle-resolved identity, a restricted sensitivity optimum, a combined calibration bound, and explicit redundant-readout consistency checks. The allocation formula is a fixed-inverse specialization of classical variance-optimal allocation, not a new general theory of quantum design.

| Parent result | Exact support | Dedicated check methods |
| --- | --- | --- |
| 3.1: free readout | Partial-swap expansion; observable-span converse; inherited project result | 01--06, 30--31; direct $4\times4$ evolution independently compared |
| 4.1: angle identity | Direct Rodrigues expansion and rotational covariance; manuscript-level extension | 14--18; symbolic trigonometric reduction and numerical controls |
| 4.2: four-setting minimum | A common reflection null direction for any three preparations; three independent nondegenerate axes remove it | 07--09; physical positive-state witnesses retained |
| 5.1: fifteen-mean inverse | Explicit diagonal, skew and symmetric reconstruction; exact rational matrix | 10--13; every scalar deletion leaves rank fourteen |
| 6.1--6.2: angle spectrum and optimum | Orthogonal decomposition of symmetric matrices; diagonal trace-free Rayleigh bound | 15--18; the unweighted contrast norm is part of the task |
| 7.1--7.2: error and projection | Pauli orthogonality, singular-value bound and convex metric projection | 21--24; no binomial maximum-likelihood claim |
| 7.3: fixed-inverse allocation | Exact binary-shot covariance; worst case attained at $I_4/4$; Cauchy--Schwarz | 19--20; continuous allocation, not exact integer optimization |
| 8.1: redundant consistency | Rank and kernel of $(-E\mathcal{M}^{-1}\ I_3)$ | 25--27,32; state-like errors remain undetectable |
| Preparation example (Section 9) | Antisymmetric projector gives $2ur\sin^2(\vartheta/2)$ | 28; inherited identity, no special input required for tomography |

## Exact conventions and independently executable matrices

The coefficient order is the one in the parent equation defining $v$: first $a_x,a_y,a_z$, then $b_x,b_y,b_z$, then $T$ in row-major order. Positive quarter-turns are 

$$
R_x=\begin{pmatrix}1&0&0\\0&0&-1\\0&1&0\end{pmatrix},\quad
R_y=\begin{pmatrix}0&0&1\\0&1&0\\-1&0&0\end{pmatrix},\quad
R_z=\begin{pmatrix}0&-1&0\\1&0&0\\0&0&1\end{pmatrix}.
$$

 The correlation convention is $\mathfrak c(T)=(T_{zy}-T_{yz},T_{xz}-T_{zx},T_{yx}-T_{xy})/2$. For example $2\mathfrak c(R_yT)_x=-T_{xy}-T_{yz}$. This fixes the sign in the explicit inverse and avoids conflating active spin rotation with passive coordinate relabeling.

The exact matrix generator constructs the three phase cases algebraically: $(A_\tau,B_\tau,C_\tau)=(1,0,0)$, $(0,1,0)$ and $(1/2,1/2,1)$ for phases $0,\pi,\pi/2$, respectively. It does not infer rational entries by rounding floating-point trigonometric values. The resulting matrices are supplied as rational CSV entries in `data/measurement_matrix_exact.csv` and `data/inverse_matrix_exact.csv`. A separate implementation evolves the actual density matrix with the Hamiltonian exponential and extracts Pauli means.

The determinant $-1/128$ depends on the stated row and coefficient order. The full rank, physical reconstruction and singular values do not depend on simply permuting that order consistently. A sign or ordering change must be applied to both the equations and the corresponding matrix.

### Three redundant relations in scalar form

Let $y_1,\ldots,y_{15}$ be the parent schedule, and append $y_{16}$ from $R_y,z$, followed by $y_{17},y_{18}$ from $R_z,x,y$, all at exchange phase $\pi/2$. The three residuals are 

$$
\begin{aligned}
r_1={}&y_{16}+y_3-y_6+y_7-y_8+y_{11}+y_{12}-y_{13},\\
r_2={}&y_{17}+\tfrac12(y_1+y_2-y_3-y_4-y_5+y_6)
             -y_7+y_8-y_{12}+y_{13},\\
r_3={}&y_{18}+\tfrac12(-y_1+y_2+y_3+y_4-y_5-y_6)
             -y_8+y_9+y_{11}-y_{13}.
\end{aligned}
$$

 The exact matrix is in `data/consistency_matrix_exact.csv`. These relations vanish on every model state; a null residual does not by itself prove positivity or identify a particular error cause. A shift by the extended model matrix times an arbitrary small coefficient vector remains invisible, even when both the old and shifted states are physical.

### The norm used for the angular optimum

The six input directions are orthonormal symmetric matrices in the Frobenius inner product. An off-diagonal basis matrix therefore has entries $1/\sqrt2$ in both of its symmetric positions. Omitting this normalization would change the displayed spectrum. The output comprises nine unweighted correlation contrasts after the marginal and known skew terms have been removed. Actual shared calibration errors can correlate those contrasts. The quarter-turn bound is proved for this declared norm and three fixed orthogonal axes, not for every physical shot budget or arbitrary-axis design.

## Shot noise, projection and explicit confidence bounds

Each scalar configuration estimates the mean $y_i$ of a binary observable with outcomes $\pm1$. The assumptions for the covariance calculation are independent trials within a configuration, independent batches across configurations, and identical initial density matrices. Correlations between experimental shots, drift, detector inefficiency or uncertain effective operators require a different covariance or likelihood.

For the raw inverse $\widehat v=K\widehat y$, $K=\mathcal{M}^{-1}$, the covariance is exactly 

$$
\operatorname{Cov}(\widehat v)=K\operatorname{diag}((1-y_i^2)/N_i)K^T.
$$

 It is not the covariance of the positivity-projected estimator, whose projection introduces nonlinear bias. A Gaussian likelihood has not been substituted for binary data in order to claim exact finite-sample confidence.

### Exact projection and numerical admission

The mathematical eigenvalue/simplex algorithm and its finite sorting, active-prefix and reconstruction steps are Lean checked. Numerical proposals are admitted through an exact rational certificate. The certificate contains the original input $M$, its exact Hermitian part $H=(M+M^*)/2$, the stored return $R$, an exactly physical candidate $P$, and positive-factor witnesses for $P$ and $Z=tI-(H-P)$. Nonnegative factor weights and exact matrix identities prove positivity; trace one is checked separately.

Let $P_*$ denote the exact nearest physical matrix to $M$, equivalently to $H$, and set

$$
 g=t-\operatorname{Re}\operatorname{tr}((H-P)P),\qquad e^2=\lVert R-P\rVert_F^2.
$$

The posterior certificate proves $g\geq0$, excess squared Frobenius loss at most $2g$, and $\lVert P-P_*\rVert_F\leq\sqrt{2g}$. For a positive requested radius $\epsilon$, checks of $g\leq\epsilon^2/8$ and $e^2\leq\epsilon^2/4$ imply $\lVert R-P_*\rVert_F\leq\epsilon$. These are universal certificate-soundness theorems; numerical eigensolver correctness is not a premise. A weighted reconstruction $V\operatorname{diag}(p)V^*$ with nonnegative $p$ is positive even if $V$ is not exactly unitary, and positive-trace normalization yields the physical candidate.

Twelve recorded source-runtime cases have Lean kernel certificates with $\epsilon=10^{-6}$: nine exact-Hermitian inputs, including dense real/complex and one-, two- and three-active-eigenvalue outputs, and three deliberately non-Hermitian inputs accepted by the source tolerance. Exact input binding verifies $\lVert M-M^*\rVert_F\leq10^{-9}$ for the tolerance path. Fresh source recomputation must match the checked witnesses. These finite records do not assert that certificate production succeeds on every possible input or numerical backend.

The diagonal floating-point input written as $(0.1,0.2,0.3,0.4)$ has exact binary-rational trace $1+2^{-55}$. Its recorded numerical return has trace $1+5\,2^{-55}$, so exact trace one fails. A separate kernel witness proves its exact nearest physical matrix is $A-2^{-57}I$ and its returned squared Frobenius error is $33\,2^{-112}$, giving error below $10^{-15}$. An original-factor proposal for a slightly non-Hermitian input failed the certificate budget; a proposal from its Hermitian target passed the same budget while retaining the original return in the distance check. An outside-tolerance input was rejected by the source, and its certificate impossibility is kernel proved. These failures remain in the evidence.

A result is certified only after finite-input/source acceptance, exact domain and factor/trace/budget checks, Lean kernel verification and axiom audit, and fresh source-to-witness matching. Failure at any stage yields no certified result. The actual candidate, stored return, bound and backend identity are retained. The ideal confidence event below is not replaced by conditional coverage among admitted records.

[[PUB05 - Numerical projection certificates proof|Posterior proof and trace defect]] · [[PUB05 - Runtime projection certificate proof|Runtime records]] · [[PUB05 - Hermitian input tolerance proof|Tolerance and rejection policy]].

### A direct bounded-outcome proof

For a binary random variable $X$ with mean $\mu$, put $\psi(t)=\log\mathbb{E} e^{t(X-\mu)}$. Then $\psi(0)=\psi'(0)=0$, and its second derivative is the variance of $X$ under exponential tilting. That variance is at most one because $X\in\{-1,1\}$. Integrating twice gives $\psi(t)\leq t^2/2$ for every real $t$. For $N$ independent copies, Markov's inequality gives 

$$
\Pr(\widehat y-y\geq\epsilon)
 \leq\inf_{t>0}\exp(-Nt\epsilon+Nt^2/2)
 =e^{-N\epsilon^2/2}.
$$

 Applying the same argument to $-X$ gives a factor two for both tails. A union bound over fifteen means gives failure probability at most $30e^{-N\epsilon^2/2}$, so 

$$
\epsilon=\sqrt{2\log(30/\delta)/N}
$$

 is a simultaneous bound with failure probability at most $\delta$. This is a direct specialization of the bounded-sum concentration framework [[#^ref-hoeffding1963|Hoeffding (1963)]]. Combining it with the parent deterministic inverse and projection inequalities gives its stated trace-distance radius. The proof is analytic; the verification suite checks its algebraic implementation, not an assertion that a finite Monte Carlo run proves coverage for every state.

### The fixed-inverse allocation is deliberately modest

The allocation weights and a concrete rounding for $B=30{,}000$ are

| Row | $w_i$ | Shots | Row | $w_i$ | Shots |
| --- | --- | --- | --- | --- | --- |
| 1 | $11/4$ | 1615 | 9 | $6$ | 2385 |
| 2 | $11/4$ | 1615 | 10 | $3$ | 1686 |
| 3 | $19/4$ | 2122 | 11 | $6$ | 2384 |
| 4 | $11/4$ | 1615 | 12 | $6$ | 2384 |
| 5 | $11/4$ | 1615 | 13 | $8$ | 2753 |
| 6 | $19/4$ | 2122 | 14 | $3$ | 1686 |
| 7 | $4$ | 1947 | 15 | $3$ | 1686 |
| 8 | $6$ | 2385 |  |  |  |

The continuous worst-case squared Frobenius error is $0.00791287448$, versus $0.0081875$ at equal allocation. The displayed rounded design gives $0.00791287488$. Its total is exactly 30,000. No exact integer optimality is claimed; the minimum theorem permits positive real allocations. This is a specific worst-state quadratic-loss comparison for the fixed raw inverse, not a claim about optimal fidelity risk or the projected estimator. The classical tomography allocation literature already treats measurement-resource optimization [[#^ref-nunn2010|Nunn et al. (2010)]].

![[Figures/PUB05-shot_allocation.png]]

*Figure caption:* Continuous allocation fractions proportional to $\sqrt{w_i}$ for the fixed inverse, with equal allocation shown for comparison. The worst-case quadratic risk is about $3.35\%$ smaller in this model. The source table gives a separate integer rounding. This is a calculated design, not a measured performance improvement.


## Closest-prior-work comparison and access boundaries

The comparison is bounded to the stated operations and measurement task. It does not establish that no mathematically equivalent construction exists elsewhere.

**Exchange-based tomography.** Liu, Wei and Nori use local operations and Heisenberg-related interactions to reconstruct multiqubit states [[#^ref-liu2004|Liu et al. (2004)]]. Their paper is the closest inspected exchange-method predecessor, not evidence for a new invention of spin tomography. Its flexibility of operations must not be identified with the fixed one-pre-rotation resource class used here. The original PDF text and equations were inspected; a screenshot request for its operation table failed, so no visual transcription of that table is asserted or reproduced.

**Observable spans.** D'Alessandro and D'Alessandro--Romano give the general observable-space setting [[#^ref-dalessandro2003|D’Alessandro (2003)]]; [[#^ref-dalessandro2006|D’Alessandro (2006)]]. The present nine-dimensional local state and the preparation-null geometry are concrete calculations within that setting. Their underlying literature is not being renamed as a new universal principle.

**Local-control experimental reconstruction.** Yang and collaborators reconstruct a joint state through a time-dependent random field on one subsystem and local readout [[#^ref-yang2020|Yang et al. (2020)]]. Their experimental controls and available time evolution differ from one pre-rotation followed by isotropic exchange. Their demonstration is precedent for local access, not a performed experiment for this paper.

**Operation-count minima.** Li and collaborators formulate specified quantum-tomography readout selection as a set-cover problem and discuss a four-operation two-spin example [[#^ref-li2017|Li et al. (2017)]]. Equal numerical counts do not make two resource problems identical. The inspected PDF text supplies this comparison; its requested figure screenshot was unavailable. Unseen figure details have not been reconstructed or used.

**Statistics and physicality.** Nunn and collaborators study analytic experimental allocation for tomography [[#^ref-nunn2010|Nunn et al. (2010)]]. Smolin, Gambetta and Smith treat eigenvalue-based nearest physical-state estimation [[#^ref-smolin2012|Smolin et al. (2012)]]. The parent supplies the particular fixed-inverse Cauchy--Schwarz allocation and convex-projection bound it uses, without claiming their general ideas as novel or calling the latter binomial maximum likelihood.

**Physical antecedents.** Partial-swap information transfer [[#^ref-ziman2001|Ziman et al. (2001)]] and the magnetic origin of hydrogen hyperfine structure [[#^ref-nistHyperfine|National Institute of Standards and Technology]] supply context. The atomic effective coupling is an input. Neither a root count, a golden population nor the number of controls determines its dimensional value.

The bibliography was checked against primary author/publisher records during this drafting session. The full Hoeffding theorem text was not fetched; the required binary-variable bound is proved above. The source register keeps this access distinction. External articles are cited but not redistributed in the package. A specialist comparison remains appropriate before an original-contribution or submission claim.

## Archived source-edition execution record

The source-edition suite has 32 named methods, run in normal and optimized Python. Both archived runs passed without errors or failures. Explicit `unittest` checks and exceptions remain active under optimization. Repeating a run does not double the count of scientific methods.

| Check | Executed scope or largest residual |
| --- | --- |
| Independent density-matrix evolution | 400 state/time/control cases; readout residual $5.69\times10^{-16}$ |
| Full two-spin inverse | 240 states of several ranks; entry residual $1.31\times10^{-16}$ |
| Arbitrary three-setting ambiguity | 100 explicit positive-state witnesses |
| Exact minimal matrix | Rational determinant $-1/128$; all 15 scalar deletions checked |
| Angle identity | 500 numerical cases; symbolic reduction also exact |
| Common-angle spectrum | 241 sampled angles, with endpoints retained |
| Independent-angle optimum controls | 600 triples; the general proof is in the parent |
| Shot covariance | 20,000 independent simulated batches; relative covariance difference $0.0142017$ |
| Allocation bound | 1,000 alternative allocations; exact Cauchy--Schwarz proof supplied |
| Calibrated inverse | 80 perturbed-control cases; recovered-state entry residual $3.33\times10^{-16}$ |
| Physicality projection | 200 cases; Frobenius bound and valid state checks |
| Redundant consistency | Exact $3\times18$ matrix, 120 state cases and state-like error control |
| Product-state preparation | 120 share/phase/rotation cases |

All numerical residuals concern finite, noiseless or simulated model calculations. They are not uncertainties for hydrogen measurements. Exact identities have analytic proofs and, where stated, rational symbolic checks; they are not inferred solely from small floating-point errors. Seeds, numerical settings and all acceptance tolerances are in the test source.

The recorded environment is Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0 on Linux x86_64. Complete environment strings and actual UTC timestamps are stored in `audit/checks_normal.json` and `audit/checks_optimized.json`. A separate function constructs the direct $4\times4$ measurement operators, while the inverse uses the analytic Bloch/correlation expressions.

### Selected inherited replay

Eighteen methods from the unchanged Pass06 implementation were run in a disposable copy. They cover the exchange, reconstruction, finite measurement and related preparation checks. Their source hashes match the preserved originals. This is not a rerun of the 216-check atomic source, the retained-environment process, the detuned sector, or the orbital-sampling archive. Overlap with the new suite is deliberate regression checking, not independent experimental evidence.

The first replay attempt lacked the ancestor's expected local `data/` directory and two methods raised file-writing errors. The final adapter creates the required disposable layout and preserves outputs separately. The initial failing record remains in the package. A plot-rendering attempt also failed on output permissions before the same generator was rerun successfully. Neither event changed a scientific formula. Draft implementation syntax and JSON scalar-serialization errors were fixed before the successful recorded runs. A draft inverse-proof entry was corrected against the positive $y$-quarter-turn matrix; the exact implemented inverse already used the correct signs. These are development events, not silently deleted scientific counterexamples.

## Reproduction, evidence identity and publication boundary

From the package root, the main commands are

    python code/run_checks.py
    python -O code/run_checks.py --out audit/checks_optimized.json
    python code/replay_inherited.py
    python code/generate_data.py
    python code/make_figures.py
    python code/build_papers.py

The mathematical tests need the pinned numerical libraries. Figure generation additionally uses Matplotlib. The supplied package builder uses XeLaTeX, Biber and the installed Libertinus family; no font files are packaged. This separately labelled working supplement uses Tectonic 0.17.0 and Biber 2.17, with its own matched-parent receipt and manifest. The original builder uses a temporary typesetting workspace and copies final PDFs and actual build logs into the supplied package. It does not run tests, publish or change predecessor files. Rebuilding changes local generated artifacts; use a working copy to preserve the received snapshot.

The figure generator reads saved CSVs rather than inventing new curves at render time. The first three figures belong to the parent; the allocation figure belongs to this companion. Every figure has a claim, data, generator and caption record. The final visual-inspection record is separate from mathematical execution.

Canonical manuscript identifiers are source-qualified. In particular, the old Pass06 label `Q06-3` denotes the inverse in its ledger but the singlet example in its report. The audit's `P06/STATE-INVERSE` and `P06/GOLDEN-PREPARATION` therefore remain distinct. The new registry connects each paper result to its precise source location rather than accepting an ambiguous old label. Environmental reset, detuned-sector and orbital records are not imported as claims of this paper.

The paper is a proof-aligned working draft. Its physical hypotheses, calibration requirements, independent-copy assumption and control limitations are essential. All ten numbered results and eight currently registered supporting results have Lean-checked declarations within their stated model and certificate assumptions; the supporting inventory may expand. No apparatus, empirical effect, independent external peer review, GitHub push, Zenodo record or journal submission is claimed. Human content approval, declarations and public rights decisions remain pending. The original textbook, preceding manuscripts and pass archives remain unchanged.


## References

- **liu2004** — Yu-xi Liu, L. F. Wei, Franco Nori. **Quantum tomography for solid-state qubits**. *Europhysics Letters*. 67, 874-880. 2004. [DOI](https://doi.org/10.1209/epl/i2004-10154-1).
^ref-liu2004
- **dalessandro2003** — Domenico D’Alessandro. **On quantum state observability and measurement**. *Journal of Physics A: Mathematical and General*. 36, 9721-9735. 2003. [DOI](https://doi.org/10.1088/0305-4470/36/37/310).
^ref-dalessandro2003
- **dalessandro2006** — Domenico D’Alessandro, Raffaele Romano. **Further results on the observability of quantum systems under general measurement**. *Quantum Information Processing*. 5, 139-160. 2006. [DOI](https://doi.org/10.1007/s11128-006-0022-5).
^ref-dalessandro2006
- **yang2020** — Pengcheng Yang, Min Yu, Ralf Betzholz, Christian Arenz, Jianming Cai. **Complete quantum-state tomography with a local random field**. *Physical Review Letters*. 124. 2020. [DOI](https://doi.org/10.1103/PhysRevLett.124.010405).
^ref-yang2020
- **li2017** — Jun Li, Shilin Huang, Zhihuang Luo, Keren Li, Dawei Lu, Bei Zeng. **Optimal experiment design for quantum state tomography**. *Physical Review A*. 96. 2017. [DOI](https://doi.org/10.1103/PhysRevA.96.032307).
^ref-li2017
- **nunn2010** — J. Nunn, B. J. Smith, G. Puentes, I. A. Walmsley, J. S. Lundeen. **Optimal experiment design for quantum state tomography: Fair, precise, and minimal tomography**. *Physical Review A*. 81. 2010. [DOI](https://doi.org/10.1103/PhysRevA.81.042109).
^ref-nunn2010
- **smolin2012** — John A. Smolin, Jay M. Gambetta, Graeme Smith. **Efficient method for computing the maximum-likelihood quantum state from measurements with additive gaussian noise**. *Physical Review Letters*. 108. 2012. [DOI](https://doi.org/10.1103/PhysRevLett.108.070502).
^ref-smolin2012
- **hoeffding1963** — Wassily Hoeffding. **Probability inequalities for sums of bounded random variables**. *Journal of the American Statistical Association*. 58, (301), 13-30. 1963. [DOI](https://doi.org/10.1080/01621459.1963.10500830).
^ref-hoeffding1963
- **ziman2001** — M. Ziman, P. Stelmachovic, V. Buzek, M. Hillery, V. Scarani, N. Gisin. **Quantum homogenization**. 2001. [Source](https://arxiv.org/abs/quant-ph/0110164).
^ref-ziman2001
- **nistHyperfine** — National Institute of Standards and Technology. **Atomic spectroscopy: Atomic states, shells, and configurations**. [Source](https://www.nist.gov/pml/atomic-spectroscopy-compendium-basic-ideas-notation-data-and-formulas/atomic-spectroscopy-10).
^ref-nistHyperfine
- **shieldsPass06** — Joseph Shields. **The atomic relation, its readable state, and the environment that remains**. 2026.
^ref-shieldsPass06
- **shieldsAtomic** — Joseph Shields. **Relational information time: Exact copy dynamics, spinorial completion, and atomic frequency ratios**. 2026.
^ref-shieldsAtomic
---

**Parent:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout]]
