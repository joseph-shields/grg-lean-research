---
title: "Tidal Reconstruction from Distance Histories — Verification Supplement"
paper_id: PUB03
author: Joseph Shields
version: "0.1r"
date: 2026-10-20
content_type: verification-supplement
status: private-working-supplement
tags: [continuance, scientific-paper, pub03, verification]
---

# Tidal Reconstruction from Distance Histories — Verification Supplement

**Working PDF:** [[PUB03 - Working PDF and build evidence|Open the matched 20 October supplement and build record]].

This supplement identifies the exact inverse problem, the proofs supporting it, what the computations check, and what they do not check. It accompanies a private working manuscript rather than a public scientific release.

**Formal proof status of this working edition.** All eleven numbered PUB03 results are Lean checked within the declared mathematical model: Lemma 3.1, Theorems 3.2, 5.1 and 8.2, Corollary 3.3, and Propositions 4.1–4.2, 6.1–6.2, 8.1 and 9.1. Proposition 8.1 includes ordered eigenvalue bounds for both one-channel errors; Theorem 8.2 includes the sharp positive-root Sylvester estimate, $d_J$ and the finite maximum under all four budgets; Proposition 9.1 includes smooth positive-Gram finite-sample and uniform-closeness counterexamples. Eleven registered source-bound PUB03 supporting claims are also checked, including the positive-Gram whitening claim. The current seven-paper working inventory has 66 of 66 numbered results Lean checked under their explicit hypotheses. PUB04 Proposition 2.1 uses the precise continuous-decay same-source statement. The supporting inventory, independent specialist review and physical validation remain open; earlier computational checks retain their recorded scope.

## The verified mathematical object

The full state is an invertible real $d\times d$ connecting-vector matrix $X$ and its velocity $V=\dot X$. A continuous symmetric matrix $\mathcal T$ supplies the Jacobi acceleration $\dot V=-\mathcal T X$. The physical application takes $d=3$ in a parallel-propagated orthonormal frame along a reference geodesic and uses that observer's proper time. The algorithm itself accepts any positive dimension.

The inverse data are the whole $C^2$ positive-definite Gram history $G=X^TX$ and a constant skew matrix $W=X^TV-V^TX$. A numerical evaluation of the tide uses $G$, $H=\dot G$, $K=\ddot G$ and $W$ at one time. The motion inverse additionally integrates $\dot X=XG^{-1}(H+W)/2$ from one compatible initial factor. These are different operations: an instantaneous eigenvalue calculation does not itself supply the axes carried through the history.

The data contract excludes unlabelled probe swaps, unknown time reparameterizations, unmodelled forces and raw finite ranges not yet converted into the tangent-space separation model. Unknown common constant length scale is permitted. Its cancellation requires that the same scale acts on $G,H,K$ and $W$. A finite measurement table plus an arbitrary interpolator is not the exact history assumed by the theorem.

### Parent identity

The matched parent PDF is `PUB03 - Working manuscript 2026-10-20-0.1r.pdf`. Its SHA-256 digest is

> `c3c7669433723041d6dfd7bb3ca174defb3dd140476156b04e99cf8ce9ff8f0a`

The working parent source, bibliography, tool and PDF digests appear in the working PDF receipt. The original delivery manifest and audit remain bound to the preserved v0.1 PDF. A file digest establishes content identity, not mathematical correctness or publication status.

## Proof, source and executable support

The parent contains eleven numbered mathematical results. The supporting computations exercise examples and boundary cases; the general claims rely on the supplied proofs.

| Parent result | Proof obligation | Dedicated checks |
| --- | --- | --- |
| Lemma 3.1 | Conserved skew pairing from the symmetric Jacobi equation; sign mapped explicitly to the predecessor convention. | 03--04, 18--19; inherited G05-1. |
| Theorem 3.2 | Existence, compatibility, invertibility, symmetric reconstructed tide, exhaustiveness and fixed-axis uniqueness. | 04, 15--17, 30; inherited G05-2. |
| Corollary 3.3 | Every constant skew record is attained, and distinct records remain distinct under fixed orthogonal axes. | 02, 13, 16; full claim follows from the inverse theorem. |
| Proposition 4.1 | Material tidal form and generalized spectrum by congruence. | 04--05, 28; inherited G05-3. |
| Proposition 4.2 | Constant material-basis, ruler and clock-unit transformations. | 02, 06--08; inherited calibration controls. |
| Theorem 5.1 | Exact nonnegative trace excess, zero-skew equality and absence of an upper bound over arbitrary skew records. | 09--11; inherited trace identity plus the scaling consequence. |
| Proposition 6.1 | Isotropic same-shape family, angular rate under expanding scale and its actual tidal operator. | 12--13; inherited same-shape construction. |
| Proposition 6.2 | Local Lorentzian metric with the required central geodesic, parallel frame and curvature components. | 14; direct metric calculation, not a matter-solution test. |
| Proposition 8.1 | Matrix and ordered-eigenvalue bounds for separate $W$ and $K$ errors. | 22--23; inherited error bounds. |
| Theorem 8.2 | The $d_B$ bound, sharp Sylvester estimate, $d_J$ and ordered spectral inequality. | 24--25; additional manuscript-level bound with a full proof. |
| Proposition 9.1 | Smooth positive-Gram ambiguity at arbitrary finite samples and uniform-norm discontinuity. | 26--27; explicit smooth constructions and proof. |

The singular-cloud, rotating-camera, drifting-ruler and nongravitational-force controls are qualifications of the declared task, not evidence that the inverse theorem fails when its hypotheses hold. The trace theorem is not a positive-semidefinite ordering; the parent gives an exact $2\times2$ counterexample.

The earlier Pass05 source [[#^ref-shields2026|Shields (2026)]] contains the main lift, material pencil, trace identity, local metric and individual-channel bounds. The full simultaneous-data theorem and the formal finite-sample controls are developed in this manuscript. Existing canonical IDs remain mapped to those source results; the new statements receive separate PUB03 identities. Neither the citation nor the ID map is treated as a proof-assistant certificate.

## Executed checks and their scope

Thirty dedicated methods passed in both normal and optimized Python. Explicit exception checks and `unittest` assertions remain active under optimization. No empirical data or external laboratory experiment enters these tests.

| Methods | Object and domain | Recorded scope |
| --- | --- | --- |
| 01--03 | Distance polarization in $d=1,2,3,4$; fixed orthogonal changes; instantaneous Wronskian conservation. | 80, 40 and 40 cases. |
| 04 | Exact rational matrices $X,V,\mathcal T$ in dimensions 1--4; symbolic rate and material-tide identities. | 72 complete states. |
| 05--09 | Generalized spectrum, material basis, constant ruler and clock changes, exact trace excess in finite numerical states. | 120 spectra; 60 bases; 100 ruler changes; 60 clock changes; 120 traces. |
| 10--14 | Trace scaling, failure of matrix ordering, symbolic isotropic family, opposite-turn spectra and central metric curvature. | Five skew scales; one exact matrix counterexample; symbolic families; 21 time comparisons. |
| 15--17, 30 | Noncommuting forward/inverse ODE comparison, fixed initial-factor gauge, determinant rate, and an exact noncommuting Gram jet. | 301 inverse times; 51 gauge times; 40 determinant cases; one symbolic family. |
| 18--21 | Nonconstant skew input, rotating camera, scale drift and a flat-spacetime caustic. | Exact analytic controls; singular input rejected. |
| 22--25 | Attained second-derivative bound, skew-record error and simultaneous errors in all four inputs. Budget rejection is tested separately. | 90 attained bounds; 100 skew errors; 240 joint errors. |
| 26--29 | Finite sampled histories, high-frequency instability, one-dimensional reduction and malformed inputs. | Five sample nodes; three frequency scales; 41 scalar times; nine invalid-input controls. |

The seeded numerical tests use individual integer seeds 1101--1124, as specified beside each generating method in `code/test_tidal.py`. Matrices used for the 72 exact states are triangular with strictly positive integer diagonals, so invertibility is guaranteed by construction rather than an approximate determinant threshold. Symbolic simplification verifies the identities exactly for those finite instances. The analytic all-dimension proof remains in the paper.

### Actual numerical residuals

The largest generalized-spectrum discrepancy over the dedicated 120-state comparison was $6.11\times10^{-16}$ in the chosen model units. The maximum trace-identity discrepancy was $3.61\times10^{-15}$. In the forward/inverse example, the largest connecting-matrix entry error was $1.78\times10^{-15}$ and the largest reconstructed-tide entry error was $1.81\times10^{-16}$. The smallest Gram eigenvalue on that record was approximately $0.781324$; the example does not approach a caustic.

The largest actual-eigenvalue-error to joint-bound ratio over 240 tests was approximately $0.683$. The separately checked inverse-root and material-form bounds also held. Their displayed decimal comparisons are numerical checks of a proved inequality, not outward-rounded interval certificates. The exactly attained second-derivative example shows small relative rounding error, at most approximately $5.05\times10^{-8}$ for its smallest error budget; the test tolerance is stated in the source rather than edited to print exact equality.

### What makes the trajectory comparison independent, and what does not

The forward model supplies an explicitly time-dependent symmetric $\mathcal T(t)$ with rotating eigendirections, unrelated to the inverse formula. It integrates $(X,V)$ by the second-order Jacobi system written as first order. Its dense solution supplies exact-model $G,H,K$ expressions using $X,V,\mathcal T$, not numerical differences of sampled distances. A separate solve then integrates the first-order shape-and-skew inverse with the initial $W$ fixed.

The two equations have different state dimensions and maximum step sizes. Both use SciPy's DOP853 implementation in the same runtime. Agreement tests the algebra and implementation interface; it is not independence of all numerical assumptions, an empirical reconstruction, or external replication. The input function and solver settings are recorded in `data/parameters.json`.

### Selected inherited replay

Fourteen unchanged Pass05 methods passed on disposable copies of the two archived Python files. They cover exact Gram identities, the generalized spectrum, right evolution, the earlier forward/inverse example, the same-shape family, local metric, ruler and time units, individual error bounds, caustic, camera, ruler drift and trace bound.

The original time-unit method additionally checks one radiation discriminant scaling identity; that incidental assertion is retained without modification and is not a new result of this paper. No clock-winding classification, complete radiation history, original 71-check geometry archive or full 32-method Pass05 suite was rerun here. The fourteen-method count is a source-replay scope, not an additional count of independent discoveries.

## The predecessor comparison

Eschenburg and O'Sullivan define the Jacobi tensor equation, derive its Riccati and trace forms, and give the conserved self-Wronskian [[#^ref-eschenburg1980|Eschenburg (1980), Section 2, Eqs. (2.1)--(2.6)]]. These are the direct antecedents. Their Wronskian convention has the opposite sign to the material record in this manuscript. The zero-Wronskian case is their Lagrange condition; it should not be redescribed as a newly discovered physical conservation law.

Cariglia and collaborators derive invariant Wronskians for linearized geodesic motion and use conserved quantities to integrate a prescribed Jacobi system [[#^ref-cariglia2018|Cariglia et al. (2018), Sections III--IV]]. The present input is instead an unknown-source Gram history with its initial skew pairing. Its first-order reconstruction does not assume complete integrability of the source geodesics.

Puetzfeld and Obukhov provide exact curvature reconstruction using generalized deviation and controlled test-body accelerations [[#^ref-puetzfeld2016|Puetzfeld (2016), Section IV]]. Their target includes the full curvature tensor using additional velocity and acceleration comparisons. The present target is smaller: one observer's symmetric tidal operator along an available distance history. Claiming that the current three-parameter motion ambiguity is a count of all gravitational degrees of freedom would confuse those different tasks.

Raychaudhuri's paper is cited for the historical congruence context [[#^ref-raychaudhuri1955|Raychaudhuri (1955)]]. The current trace proof is written out and its detailed matrix antecedent was inspected in Eschenburg and O'Sullivan. The original Raychaudhuri journal metadata and abstract were available, but a full publisher-page fetch did not complete in this session; no uninspected original formula is used as a proof premise.

The bounded search covered combinations of Jacobi tensors, Gram matrices, Wronskians, inverse reconstruction, distance histories and congruence geometry. The source register records successful reads and access limitations. An absent search match is not proof of novelty. The contribution sentence therefore emphasizes a self-contained inverse classification, direct pencil and stability contract, not first-ever geodesic reconstruction. Specialist review of the combined statement remains pending.

## Data, figures and operational limits

Three figures are generated from the supplied CSV files. The same-shape data contain 201 exact-formula sample times. The caustic data contain 303 generalized-eigenvalue evaluations at three error budgets. The finite-sampling figure contains 401 dense model points, with only the five integer sample values marked as the shared sampled record. The forward/inverse CSV separately contains 301 comparison times. None of these tables is astronomical or laboratory data.

Figure labels, units, markers and line styles distinguish the cases without relying on color alone. SVG and PDF retain vector output. All figures also have PNG alternatives and a prose description in the figure ledger. A file rendered with vector geometry is not thereby PDF/UA tagged or fully accessibility-certified; those technical qualifications remain separate.

The mathematical error theorem assumes bounds on four matrices. It does not derive those budgets from a sensor, select a smoothing scale or estimate finite-probe corrections. Any observational implementation must model the timing, common clock, label tracking, frame transport, finite range-to-Gram conversion and measurement covariance before attaching a physical uncertainty to the result. The finite-sample and high-frequency examples show why these obligations cannot be bypassed by exact algebra.

## Reproduction and preservation

From the extracted package root, execute

> python code/run_checks.py\
> python code/make_figures.py\
> python code/build_papers.py

The first command runs the dedicated suite normally and optimized, executes the selected inherited tests and regenerates data. It records actual process start/end times, commands, exit codes, source hashes and stdout/stderr hashes. It stops on a failed child command. No network installation is performed. The second command only renders saved CSV inputs. The third is the original XeLaTeX/Biber build command for the delivered v0.1 edition. The separate working paper PDF and current supplement were rendered with Tectonic 0.17.0 and Biber 2.17; their exact identities are in the working PDF receipts.

The tested environment is Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and Matplotlib 3.10.8. XeLaTeX and Biber are required for the original package build; the working edition used Tectonic and Biber. These are the recorded runtime versions, not a claim that every platform with those package names has been tested. Reproduction on a separate local machine remains a portability check.

The input Pass05 archive, the existing Number Ocean and scheduled-recovery manuscripts, the textbook and the ten-pass plan are unchanged. The selected ancestor source files and house style files are copied byte-for-byte; their hashes and originating archive members are preserved. External article PDFs and font binaries are not distributed. Installed fonts are used only for typesetting, with normal embedding in generated PDFs.

The public evidence, rights/licensing, final author declarations and release decisions are pending. AI assistance is disclosed in the parent. No DOI has been reserved, no submission made, and no GitHub or Zenodo write authorized by this build. This is a manuscript and an executable evidence package ready for content review, not a substitute for that review.


## References

- **eschenburg1980** — Jost-Hinrich Eschenburg, John J. O’Sullivan. **Jacobi tensors and Ricci curvature**. *Mathematische Annalen*. 252, (1), 1-26. 1980. [DOI](https://doi.org/10.1007/BF01420210).
^ref-eschenburg1980
- **cariglia2018** — Marco Cariglia, Tsuyoshi Houri, Pavel Krtouš, David Kubizňák. **On integrability of the geodesic deviation equation**. *The European Physical Journal C*. 78. 2018. [DOI](https://doi.org/10.1140/epjc/s10052-018-6133-1).
^ref-cariglia2018
- **puetzfeld2016** — Dirk Puetzfeld, Yuri N. Obukhov. **Generalized deviation equation and determination of the curvature in General Relativity**. *Physical Review D*. 93. 2016. [DOI](https://doi.org/10.1103/PhysRevD.93.044073).
^ref-puetzfeld2016
- **raychaudhuri1955** — Amalkumar Raychaudhuri. **Relativistic cosmology. I**. *Physical Review*. 98, 1123-1126. 1955. [DOI](https://doi.org/10.1103/PhysRev.98.1123).
^ref-raychaudhuri1955
- **shields2026** — Joseph Shields. **The shape, the carried turn, the clock and the complete history**. 2026.
^ref-shields2026
---

**Parent:** [[PUB03 - Tidal Reconstruction from Distance Histories]]
