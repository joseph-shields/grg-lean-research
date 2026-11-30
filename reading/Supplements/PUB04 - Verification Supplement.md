---
title: "Positive Source-Pair Preparations for Separating Screened Field Responses — Verification Supplement"
paper_id: PUB04
author: Joseph Shields
version: "0.1d"
date: 2026-10-20
content_type: verification-supplement
status: proof-aligned-working
tags: [continuance, scientific-paper, pub04, verification]
---

# Positive Source-Pair Preparations for Separating Screened Field Responses — Verification Supplement

> [!info] Matched working edition
> [[PUB04 - Working PDF and build evidence|Open the working manuscript, supplement and build receipt]]

## Parent, scope and evidence types

This working supplement accompanies *Positive Source-Pair Preparations for Separating Screened Field Responses*, proof-aligned working manuscript PUB04 version 0.1g. It records the claim-to-proof chain, the contribution comparison, the exact finite certificate and fresh execution. It is not a separate experimental paper or a certificate that the adopted field describes ordinary matter.

Parent PDF SHA-256:

`432d0e2667edb22521321fd16ebbd0ab7c1bbac3b359c87ff317b2c91a853884`

The preserved author-review parent audit is `audit/parent_manuscript.json`. The printed hash identifies the matched working parent PDF; its source, bibliography, tool and output hashes are in the proof-package build receipt.

There are four evidence layers. Written proofs present the mathematical argument. For the current authoritative working manuscript 0.1g, Lean checks all eleven numbered results, including Proposition 2.1 under its explicit globally continuous decaying same-source competitor premise. Lean checks the distributional point-source identity and pointwise uniqueness among competing kernels $H=G+D$ whose difference $D$ is globally continuous and decays to zero, without a $C^2$ or global $L^1$ requirement. It separately checks almost-everywhere equality for globally $L^1$ same-source differences.

A compact-test Lean proof derives the static field operator from the written quadratic action under explicit full-space integrability; singular point Green fields are handled by the separate distributional theorem. A source-hashed high-precision calculation independently checks the finite $R=0.2$ label-mixing variance values without treating them as measurements.

Exact integer and rational checks certify the finite root graph, preparations and algebraic examples. Floating-point tests check implementations of the inverse, finite-source integrals, rate recovery and covariance under recorded tolerances. A numerical agreement residual is not an uncertainty on an actual instrument. Empirical realization and independent external replication remain open.

The model fixes a connected root graph, a positive static kinetic family, prescribed sources and a linear response. The finite-size result additionally assumes fixed, compact spherical profiles, non-overlap and factorization of spatial and internal source preparation. The optimal contrast holds for cancellation over every coefficient vector of the stated invertible class table. It does not optimize preparation cost, instrument dynamic range or all possible nonlinear measurements.

## Proof and implementation map

The semantic identities below remain stable if equation or theorem numbers change. The manuscript gives eleven numbered mathematical results, each with a proof. Tests are named by their two-digit suffix in `code/test_filtering.py`; they support implementation checks rather than replace the proofs.

| Identity | Main-paper location and proof job | Selected checks |
| --- | --- | --- |
| PUB04/GREEN | Section 2: orthogonal scalar Green sectors | 02, 20, 21, 30 |
| PUB04/BALANCED | Section 3: nonnegative fixed marginals and isolation | 05--07 |
| PUB04/CLASS-INVERSE | Section 4: class lift, inverse and weighted orthogonality | 01--04, 15--16 |
| PUB04/PURE-INTERVAL | Section 4: necessary and sufficient positivity interval | 13 |
| PUB04/SHARP-CONTRAST | Section 5: inverse row, total variation and extremizers | 08--12, 14 |
| PUB04/PINNING | Section 6: normalized resolvent square and spectral preservation | 17--20 |
| PUB04/FINITE-SOURCE | Section 6: spherical exterior average, amplitude and rate | 21--23 |
| PUB04/RATE-ERROR | Section 6: logarithmic interval endpoints | 24 |
| PUB04/ALLOCATION | Section 7: Cauchy--Schwarz optimum and covariance | 27--29 |
| PUB04/LEAKAGE | Section 8: zero-sum preparation error and response range | 25--26, 31--32 |
| PUB04/RANGE-NULLS | Section 9: common kinetic law and specified extension | 30 |

  : Paper-specific identities and their support. Multiple methods can share one mathematical object; the table is not a count of independent discoveries.

The first four background ingredients---Green functions, projector identities, fixed-marginal orthogonal expansions and optimal linear allocation---have established antecedents. The prior project note supplied the balanced filter, class inverse, finite pinning and fixed-size range separation. The present manuscript makes that argument self-contained and adds the sharp cancelling contrast, individually pure positivity intervals, the explicit optimal preparations, and deterministic preparation/rate controls. The covariance allocation is derived as a special case of classical design reasoning, not credited as a new general design theory.

## The finite root certificate

All roots are stored as integer vectors representing twice the physical root coordinate. The 112 integer roots have two nonzero entries $\pm2$; the other 128 have eight entries $\pm1$ and an even number of minus signs. The generator enumerates exactly this set, verifies uniqueness, and computes every ordered pair. Dividing the integer dot products by four yields the five relations. Row populations give $(1,56,126,56,1)$, and the inner-product-one adjacency gives the integer Laplacian.

For each listed eigenvalue, the code evaluates the polynomial 

$$
P_\lambda=\prod_{\rho\ne\lambda}\frac{L-\rho I}{\lambda-\rho}
$$

 and retains the integer matrix $240P_\lambda$. Exact checks verify its divisibility during construction, $L(240P_\lambda)=\lambda(240P_\lambda)$, all 25 products, the sum $240I$ and the ranks obtained from its trace. The class coefficients are then read from those matrices and checked constant on every relation. They are not inserted into the projector construction as a target answer.

The dense products use signed 64-bit integers. An absolute row-sum bound for each factor $L-\rho I$ is at most 112 for the nonnegative levels used here. The four-factor numerator has row norm at most $112^4$; multiplying it by 240 remains below $3.8\times10^{10}$, well below $2^{63}-1$. The later scaled-projector products have the bound $240\cdot112^2<3.1\times10^6$. Thus these exact checks do not rely on unnoticed integer wraparound. Rational class calculations use Python integers, `Fraction` and SymPy.

Writing $C_{\lambda s}=c_\lambda(s)$, $W=\operatorname{diag}(n_s/240)$ and $D=\operatorname{diag}(d_\lambda)$, the certificate gives 

$$
CWC^T=D,\qquad \det C=2\,304\,000,
 \qquad (\det C)^2=5\,308\,416\,000\,000=\det D/\det W.
$$

 This supports the exact five-class inverse. It also proves that a claim of five-coefficient recovery from only four unaugmented class means would fail.

The two balanced preparations per sector are checked using integer numerators at all $8\times240^2=460\,800$ entries. For the extremal preparations, exact rational class weights prove normalization, disjoint support and the required modal difference; all $460\,800$ lifted entries and both marginals are additionally checked numerically. These are overlapping checks of the same sixteen distributions, not sixteen observations.

### A second route to the contrast optimum

The proof uses total variation. An independent numerical linear program instead treats the ten class probabilities and the contrast as eleven unknowns. It imposes the five cancellation equations and two normalization equations, requires all variables nonnegative and maximizes the contrast. The four optima agree with $240/29$, $40/3$, $80$ and $30$. Numerical optimization is a check of those finite examples; the general upper bound follows from the written proof.

A further exact test builds random invertible response tables with a constant row, at sizes two through six. For each nonconstant coefficient it constructs the normalized positive and negative parts of the inverse row and verifies the target coefficient vector. There are 225 such targets in the fixed seeded run. This checks the general algebra separately from the root-graph table.

## Finite sources and recorded numerical outputs

The numerical demonstration uses one model length unit. It sets $\mu=1$, $\eta=1/20$, pinning depths $a=b=10$, and two normalized uniform spatial balls of radius $0.05$. The two inversion radii $0.2$ and $0.6$ exceed the sum of support radii. No electromagnetic calibration or measured source size is inserted.

A uniform ball contributes 

$$
H(x)=\frac{3(x\cosh x-\sinh x)}{x^3},\qquad H(0)=1.
$$

 The implementation uses a small-$x$ series to avoid subtractive cancellation, and rejects inputs outside its documented stable numerical range rather than silently returning an overflow. It is checked against direct radial integration. The spherical angular identity is checked independently by numerical quadrature in nine cases.

| Level | $F_l(0.2)$ | $F_l(0.6)$ | Recovered $\kappa_l$ |
| --- | --- | --- | --- |
| 28 | 0.174460270711 | 0.044497674909 | 3.415650255320 |
| 48 | 0.108760812778 | 0.024196616135 | 3.757345746511 |
| 58 | 0.091083303735 | 0.019476641318 | 3.856396617543 |
| 60 | 0.088187879929 | 0.018732803770 | 3.872983346207 |

  : Exact-model input followed by floating-point class preparation and inversion. Values shown are rounded from `endpoint_recovery.json`; they are not measured estimates.

The 144-case rate sweep crosses three values of $\mu$, four of $\eta$, three paired internal profiles and all four sectors. It constructs the class means and averages them with the positive preparation probabilities before applying the rate inverse. It does not start the inverse from a hand-entered target exponential. The maximum relative rate residual is $6.89\times10^{-15}$, below the fixed acceptance tolerance $2\times10^{-11}$.

Other checks compare rational five-class pinning with a full $240\times240$ matrix inverse, verify the defect eigenstate, and sum actual lifted pair probabilities against the full matrix kernel. These catch normalization or basis errors that a formula-only comparison could miss. They still share the same adopted field and source model.

### Noise is not the same as contrast

For equal sign counts and total trial count $M$, the following are coefficients of $M\operatorname{Var}(\widehat F_l)$ from class randomization alone at $R=0.2$. No instrumental noise is added to this table.

| Level | Balanced pair | Maximum-contrast pair |
| --- | --- | --- |
| 28 | 2.20951413 | 0.49058443 |
| 48 | 2.22812160 | 0.30859679 |
| 58 | 2.23165435 | 0.03719046 |
| 60 | 2.23217341 | 0.12916613 |

  : Label-induced variance for the fixed finite-source example. The larger mean contrast does not turn directly into its square as a precision gain.

The class-stratified covariance check is a different calculation. It uses 30,000 synthetic Gaussian batches, total count 2,400 and single-trial standard deviation 0.2, with population-proportional class allocations. Its empirical diagonal variances are required to agree with the analytic covariance within 3.5 percent. That Monte Carlo tolerance belongs to a simulated covariance check, not to a proposed physical measurement. Integer count rounding and unequal real class variances require their actual covariance to be propagated.

## Controls that must remain visible

The main-paper error bound assumes fixed source profiles. As an explicit control, retain the same field but change one pinning depth from 10 at the first radius to 5 at the second. The level-28 inverse returns approximately $3.98790$ instead of $3.41565$. The error is explained by the changed source amplitude, not by a changed graph eigenvalue.

![[Figures/PUB04-source_drift.png]]

*Figure caption:* A fixed field can appear to change its range when the source changes during the scan. The first-radius depth remains 10, the second source remains at depth 10, and only the first source's second-radius depth is varied. All curves are calculated from the same field parameters.


The prescribed kinetic extension $Z=I+\eta L+\zeta L^2$ instead gives a fixed residual direction. Its two range residuals are $(150,10)\zeta/\mu^2$. Their ratio is not a unique fingerprint: other changes can imitate it. The finite certificate only proves what this particular extension implies.

![[Figures/PUB04-kinetic_residual.png]]

*Figure caption:* The specified kinetic extension moves the two division-free range residuals in a fixed direction. Here $\mu=1$. These are model consequences, not measured deviations from the original law.


Preparation-error tests preserve valid probability vectors while mixing the intended distributions with other class weights. Two hundred seeded cases obey the total-variation bound; their largest error-to-bound ratio is approximately 0.6423. The bound needs the actual or independently bounded class-response range. Uniform single-source marginals alone do not guarantee that a desired pair correlation has been prepared.

Further controls reject negative pinning, nonpositive inverse-length scales, invalid probabilities, overlapping source supports and nonpositive logarithm inputs. A force transform recovers the expected factor $1+\kappa_lR$. A deliberately nonlinear fringe average fails the linear-phase interpretation. The code does not treat that failure as a new field effect.

## Predecessors, contribution and access limits

The closest mathematical comparison has three parts. First, Lancaster-type expansions hold the marginals fixed while encoding dependence through orthogonal functions. The original 1958 publication is credited historically [[#^ref-lancaster1958|Lancaster (1958)]]; the accessible positivity formulation inspected for this draft is Szabłowski's Section 3, particularly the expansion around equation (3.9) [[#^ref-szablowski2022|Szabłowski (2022)]]. Direct access to the original Lancaster full text and its associated correction record was not obtained. No theorem from either uninspected item is used as a proof premise.

Second, the class/projector transform is association-scheme algebra. Godsil's author-hosted notes give the idempotent basis, the Bose--Mesner algebra and the orthogonality relation; Sections 1.3--1.5 and 3.1--3.2 were read [[#^ref-godsil2010|Godsil (2010)]]. The specific 240-root table is independently regenerated in this package. It is not claimed that the change of basis or the root coordinates are new.

Third, the inverse-row norm and optimal sign allocation are closely related to signed design geometry. Dette and Holland-Letz's introduction presents Elfving's boundary representation and its classical $c$-optimal-design setting [[#^ref-dette2009|Dette (2009)]]; [[#^ref-elfving1952|Elfving (1952)]]. Their more general heteroscedastic parameter model is not needed here. The main paper proves its finite known-variance formula directly by Cauchy--Schwarz. Original Elfving metadata and the accessible modern statement were inspected; an original full-text review is not claimed.

Kan and Shiraishi supply an earlier graph-indexed Abelian gauge construction with a Laplacian mass matrix [[#^ref-kan2005|Kan (2005), Section III]]. The manuscript's static Green function is derived directly from its explicitly adopted quadratic functional. The source preparation, stability and range calculations in the project lineage are separately cited [[#^ref-shieldsSource|Shields (2026)]]; [[#^ref-shieldsStability|Shields (2026)]]; [[#^ref-shieldsPass04|Shields (2026)]]. Their previous spectral enclosures and quantum-field claims are not new verification results of this manuscript.

The distinctive assembled contribution is the fixed-marginal positive preparation protocol for this response, the sharp two-preparation cancellation limit and explicit extremizers, and the finite-source/error conditions needed to use its range readout. The general linear-algebra and variance mechanisms are established tools. The search is bounded, not a proof that no equivalent construction has appeared elsewhere. A specialist contribution review remains pending. The search questions, access failures and exact inspected locations are recorded in `review/LITERATURE_REVIEW.md`.

## Actual execution, development correction and reproduction

The dedicated suite contains 32 methods. Both normal and optimized Python runs passed, with explicit exception- or `unittest`-based assertions that are not removed by optimization. The recorded environment is Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. These versions identify this execution, not a claim that other environments have already been tested.

The selected predecessor replay executes 21 unchanged methods from the earlier 24-method filter suite. The three excluded methods concern earlier stability, contact and low-momentum spectral calculations outside this paper's verification scope. The original large graph/gauge/stability/source suites and their historical 125/78/100 counts were *not* rerun for this manuscript. Source hashes before and after the selected replay agree. An unchanged-source replay is not an independent external replication.

A development run initially failed one newly typed determinant fixture while 31 methods passed. The expected determinant had been mistyped as $-4\,147\,200$ instead of $2\,304\,000$ in the declared order. Exact inverse and orthogonality assertions already passed. The expected scalar was corrected and the independent determinant-square identity added. No field law, projector, probability, inverse or numerical tolerance changed. The failed run, its hashes and correction explanation remain in `audit/`; the successful runs do not erase that history.

From the package root, after installing the recorded dependencies:

    python code/check_package.py
    python code/run_checks.py
    python -O code/run_checks.py --record dedicated_optimized.json
    python code/replay_inherited.py
    python code/generate_data.py
    python code/make_figures.py
    python code/demo.py
    python code/build_papers.py

The first command checks the frozen download. Regeneration should run in a working copy; its new timestamps and PDF bytes are not expected to match the original manifest. These are local computations only. The supplied package build uses XeLaTeX, Biber and its installed house-style fonts; no font binaries are redistributed. This separately labelled working supplement uses Tectonic 0.17.0 and Biber 2.17 with the already built working manuscript PDF. Its own receipt and manifest identify the matched parent, changed source and generated PDF. Regeneration must record new hashes rather than impersonate the frozen artifact.

The package includes the two PDF documents, editable sources, five figures with their generating code, exact preparation data, current execution logs, predecessor source snapshots and a prior-board snapshot. It contains no external-paper PDF, new empirical dataset or public release receipt. Final author approval, external review, local-PC portability, public evidence access and licensing remain separate gates.


## References

- **godsil2010** — Chris Godsil. **Association schemes**. *University of Waterloo*. 2010. [Source](https://www.math.uwaterloo.ca/~cgodsil/pdfs/assoc2.pdf).
^ref-godsil2010
- **szablowski2022** — Paweł J. Szabłowski. **On positivity of orthogonal series and its applications in probability**. *Positivity*. 26. 2022. [DOI](https://doi.org/10.1007/s11117-022-00883-4).
^ref-szablowski2022
- **lancaster1958** — H. O. Lancaster. **The structure of bivariate distributions**. *The Annals of Mathematical Statistics*. 29, (3), 719-736. 1958. [DOI](https://doi.org/10.1214/aoms/1177706532).
^ref-lancaster1958
- **kan2005** — Nahomi Kan, Kiyoshi Shiraishi. **Divergences in quantum electrodynamics on a graph**. *Journal of Mathematical Physics*. 46. 2005. [DOI](https://doi.org/10.1063/1.2109687).
^ref-kan2005
- **dette2009** — Holger Dette, Tim Holland-Letz. **A geometric characterization of c-optimal designs for heteroscedastic regression**. *The Annals of Statistics*. 37, (6B), 4088-4103. 2009. [DOI](https://doi.org/10.1214/09-AOS708).
^ref-dette2009
- **elfving1952** — G. Elfving. **Optimum allocation in linear regression theory**. *The Annals of Mathematical Statistics*. 23, (2), 255-262. 1952. [DOI](https://doi.org/10.1214/aoms/1177729442).
^ref-elfving1952
- **aimE8** — American Institute of Mathematics. **What is E_8?**. [Source](https://aimath.org/e8/e8.html).
^ref-aimE8
- **shieldsSource** — Joseph Shields. **Source selection and range tests in an E_8-indexed gauge theory**. 2026.
^ref-shieldsSource
- **shieldsStability** — Joseph Shields. **Stability and low-energy signatures of an E_8-indexed abelian gauge theory**. 2026.
^ref-shieldsStability
- **shieldsPass04** — Joseph Shields. **Separating the field modes by retaining the relation between sources**. 2026.
^ref-shieldsPass04
---

**Parent:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses]]
