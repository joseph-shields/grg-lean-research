---
title: "Quadrupole Recovery from Orbital Precession — Verification Supplement"
paper_id: PUB06
author: Joseph Shields
version: "0.1"
date: 2026-10-11
content_type: verification-supplement
status: author-review
tags: [continuance, scientific-paper, pub06, verification]
---

# Quadrupole Recovery from Orbital Precession — Verification Supplement

## The object certified by this record

This supplement accompanies the version 0.1 manuscript *Quadrupole Recovery from Orbital Precession: Completeness, balanced directions and robustness of secular readouts*. The parent PDF has SHA-256

::: center
`9dfef8f06cad966b22818f2861265671e8b466b527efa45fa1daf9289a7b034b`

The complete source, bibliography and PDF identifiers are also in `audit/parent_manuscript.json`. A rebuilt PDF may have different metadata and therefore a different byte hash; the source and mathematical version must remain identified separately.

The manuscript supplies ten numbered propositions, lemmas, theorems or corollaries with proofs. Its unknown is one fixed real symmetric trace-free $3\times3$ mass-quadrupole tensor, including $G$. Its domain is a leading, stationary, exterior, orbit-averaged perturbation of the Kepler problem. The paired and balanced measurements have explicit direction, scale, time and noise assumptions. No empirical dataset, full relativistic fit, astrophysical detection, proof-assistant certificate or external peer review is claimed.

The dedicated calculation passed 34 named methods in both normal and optimized Python. A separate replay passed 21 selected unchanged methods from the earlier gravity note. These are overlapping checks, not 55 independent confirmations. The archived S301 non-detection is cited only as prior source context; it was not rerun for this manuscript. The older planetary, cosmological, gravity-coefficient and full ancestral suites are outside this replay.

### Coordinates and normalization

The implementation uses the Frobenius-orthonormal tensor basis 

$$
\begin{aligned}
 E_1&=\operatorname{diag}(1,-1,0)/\sqrt2,& E_2&=\operatorname{diag}(1,1,-2)/\sqrt6,\\
 E_3&=(e_1e_2^T+e_2e_1^T)/\sqrt2,&
 E_4&=(e_1e_3^T+e_3e_1^T)/\sqrt2,\\
 E_5&=(e_2e_3^T+e_3e_2^T)/\sqrt2.
\end{aligned}
$$
^eq-basis

 Thus $Q=\sum_a q_aE_a$ and $\left\lVert q\right\rVert_2=\left\lVert Q\right\rVert_F$. Tangential components are recorded in an orthonormal basis at each normal; rotating that local basis does not change the information eigenvalues when its noise is isotropic. The normal points along angular momentum, not along an unlabelled drawing of the orbital plane.

The unnormalized potential has units $L^2T^{-2}$, $Q$ has units $L^5T^{-2}$, and both normalized secular readings have units of $Q$. All new example inputs use chosen model units. Equal normalized errors are not asserted for raw apsidal and nodal observations. The common-rotation nuisance has units $T^{-1}$ before multiplication by $b=h/(2C)$.

## Exact spectral details for missing orbit records
The manuscript's balanced inverse follows from explicit second and fourth directional moments. This section supplies the smaller calculations behind its exact loss-of-orbit constants. They concern a recomputed retained-data inverse, not a fixed six-plane inverse filled with zeros after missing records.

### One plane and two subspace angles

For a unit normal $n$, the adjoint of the tangent readout $D_nQ=(I-nn^T)Qn$ has image 

$$
\mathcal V_n=\{\operatorname{sym}(vn^T):v\cdot n=0\}.
$$

 If $v_1,v_2$ are orthonormal tangent vectors, then $\sqrt2\operatorname{sym}(v_jn^T)$ is an orthonormal basis of this two-dimensional tensor subspace. Consequently $D_n^*D_n$ is one half of the orthogonal projector onto $\mathcal V_n$.

To compare two planes, rotate coordinates to $n=e_3$, $m=(\sin\theta,0,\cos\theta)$. Use tangents $e_1,e_2$ at $n$, and $(\cos\theta,0,-\sin\theta),e_2$ at $m$. The cross-Gram matrix between the corresponding normalized tensor bases is diagonal, with entries 

$$
\cos(2\theta),\qquad\cos\theta.\tag{2}
$$
^eq-crossgram

 Its singular values are the two principal cosines. This follows directly from 

$$
2\langle\operatorname{sym}(vn^T),\operatorname{sym}(wm^T)\rangle_F
 =(v\cdot w)(n\cdot m)+(v\cdot m)(n\cdot w).
$$

 For two icosahedral axes, $|n\cdot m|=1/\sqrt5$, giving principal cosines $3/5$ and $1/\sqrt5$. A pair of projection subspaces with principal cosine $c$ contributes eigenvalues $1+c,1-c$ on its associated two-plane. Including the factor $1/2$, the two erased orbit contributions therefore have eigenvalues 

$$
\frac45,\ \frac15,\ \frac12+\frac1{2\sqrt5},\
 \frac12-\frac1{2\sqrt5},\ 0.\tag{3}
$$
^eq-twoerasures

 Subtracting these from the full information $6I/5$ proves the four-retained-plane spectrum and minimum $2/5$. One omitted plane similarly gives minimum $7/10$.

### The two three-plane classes

Let $v_i$ be unnormalized nonzero normals and $E_a$ the basis in [[#^eq-basis|Eq. (1)]]. The exact information entries are 

$$
H_{ab}=\sum_i\left[
 \frac{v_i^TE_aE_bv_i}{v_i^Tv_i}
 -\frac{(v_i^TE_av_i)(v_i^TE_bv_i)}{(v_i^Tv_i)^2}\right].\tag{4}
$$
^eq-entry

 The apparently ordered first scalar is symmetric in $a,b$, by transposition. This expression uses no numerical square-root normalization of the input normals.

Write $s$ for the sign of $(n_1\cdot n_2)(n_2\cdot n_3)(n_3\cdot n_1)$. Reversing individual normals preserves this sign and can make all three dot products $s/\sqrt5$. Every triple has Gram determinant $2/5+s\,2/(5\sqrt5)>0$. Two triples in the same class therefore differ by an orthogonal transformation and sign choices, both of which preserve the information spectrum.

In the six-normal order used by the manuscript, the triples $(1,2,3)$ and $(1,3,5)$ represent $s=-1$ and $s=+1$ respectively. Substitution of their golden coordinates in [[#^eq-entry|Eq. (4)]], using $\varphi^2=\varphi+1$, gives the characteristic polynomial 

$$
\det(zI-H)=
 \left(z-\frac35-\frac{s\sqrt5}{5}\right)
 \left[z^2+\left(-\frac65+\frac{s\sqrt5}{10}\right)z
            +\frac3{10}-\frac{3s\sqrt5}{50}\right]^2.\tag{5}
$$
^eq-char

 This is an algebraic factorization, independently checked by exact symbolic substitution in method 18. Its roots are precisely the triple eigenvalues displayed in the manuscript. It establishes the two classes as an exact finite classification, rather than inferring all possible triples from an unlabelled numerical minimum.

The smaller root in either squared factor is greater than $3/5-1/\sqrt5$. The simple root for $s=-1$ attains that lower value. Thus the sharp worst-three-plane constant is $3/5-1/\sqrt5$. All three-plane subsets have full rank; no two-plane subset does. The other retained-set constants follow from [[#^eq-twoerasures|Eq. (3)]] and the balanced identity.

![[Figures/PUB06-lost_orbits.png]]

*Figure caption:* Smallest information eigenvalues among all subsets of the six prescribed axes. Each point summarizes the exact finite subset inventory, with spectra also supplied analytically. Three retained axes are sufficient even in the worst subset. Zero values for one and two axes reflect actual null spaces, not a failure of floating-point precision.


The finite system is related to fusion-frame reconstruction, but it does not import a general optimality claim from a different estimator. Kutyniok and collaborators analyze noise and subspace erasures within specified linear minimum-mean-square error schemes [[#^ref-kutyniok2009|Kutyniok et al. (2009), Sections 2--3]]. Here the source tensor is a fixed unknown, the retained inverse is recomputed, and the constants belong to these particular orbital subspaces. Global erasure-optimality over every six-plane design has not been established.

## Nuisance separation and falsification controls

The manuscript's paired reversal compares two matched orbits with opposite angular momenta and the same normalization $b=h/(2C)$. It is not enough to change a plus sign in processed data: the parity is derived from the raw plane-rate equation. The quadrupole term has one parity and the specified common-rotation term another after normalization. The difference recovers the quadrupole reading while the sum retains the nuisance.

![[Figures/PUB06-reversed_pairs.png]]

*Figure caption:* Calculated control with a common rotation term. Six unpaired nominal quadrupole inversions become biased as the nuisance increases. Matched reversed pairs separate it. The input tensor, common scale, nuisance direction and all 81 amplitudes are fixed in the generator. No real counter-orbiting system, noise advantage at fixed cost, or astronomical detection is asserted.


A mismatch in an assumed matched pair prevents exact cancellation. Method 32 changes an orbital direction and confirms nonzero leakage rather than silently changing the quadrupole to absorb it. A parity-separated common rotation is not uniquely identified as instrument drift: another physical term with the same dependence can remain in that even channel. Counter-orbit proposals in the literature likewise require matched dynamical and geometric conditions [[#^ref-iorio2024|Iorio (2024), Sections 2--3]].

For a general nuisance design $B$, correlated data covariance $\Sigma$ is whitened before projecting away the nuisance span. The resulting quadrupole design must still have rank five. Method 26 deliberately places a source-sensitive direction in the nuisance span; the implementation rejects recovery. Method 27 distinguishes a perturbation inside the quadrupole model's column space, which changes the fitted tensor without a residual, from a perturbation outside it, which is detectable by the residual. A small residual is therefore not a complete validation of the physical force or control model.

With no nuisance, six tangent readouts supply 12 scalar values and five coefficients. For independently Gaussian noise and known covariance the whitened residual has seven degrees of freedom. The 16,000 generated batches give mean 7.0332 and variance 14.1253, compared with exact values 7 and 14. The sample coefficient covariance differs from its analytic covariance by about 1.69% in Frobenius relative norm. These are finite simulation comparisons of a supplied noise model, not empirical uncertainty estimates.

The calibration bounds use a fixed, consistently oriented source frame and tangent representation. Raw astrometric direction estimates, rate estimates and their normalization can be statistically dependent; they require a joint covariance or calibrated error model. The companion only tests the finite bounds and linear models actually stated. Exactly circular orbits are explicitly refused as measured apsidal inputs.

## Proof-to-computation map

The proof carries the quantifiers over continuous tensor states and arbitrary admitted normal families. The tests cover exact identities, finite complete subfamilies and independent numerical implementations. Their finite ranges are not used as substitutes for the general arguments.

  Methods   Object                                               Scope and independent comparison
  --------- ---------------------------------------------------- ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------
  01--05    Coordinates, force, averaging and positive sources   40 basis round trips; symbolic force gradient; six eccentricities for Kepler averages; 12 direct force/eccentricity-vector averages; 48 positive shells with 200 quadrature nodes each.
  06--09    Exact rank and full inverse                          All 127 nonempty subsets of seven rational-direction candidates; perpendicular blind tensor; two-full-plane inverse and consistency/parallel guards. The inverse test attempts 180 random pairs, skipping a declared near-parallel band.
  10--11    Two-orbit sensitivity                                201 angle cases; exact characteristic polynomial of the diagonal trace-free information block.
  12--16    Balanced design                                      All 81 fourth-moment entries; symbolic $5\times5$ information identity; 240 tensor inverses; 160 alternative six-plane designs; 100 single-plane spectra.
  17--21    Missing orbit records                                All 63 nonempty subsets; two exact triple classes; 15 two-erasure spectra; 101 subspace-angle cases; 42 full-rank retained-set reconstructions.
  22--23    Calibration and inverse bounds                       200 direction/gain cases; 100 pseudoinverse error comparisons, including actual-to-bound checks.
  24--28    Weighted inference and nuisance                      Correlated covariance; projection versus enlarged normal equations; nuisance rank failure; blind/visible residual controls; 16,000 independent Gaussian batches.
  29--34    Reversal and domain controls                         120 matched pair cases; raw parity signs; exact covariance identities; direction mismatch; 80 common frame rotations; nonfinite, malformed and degenerate inputs.

Largest recorded numerical residuals include $1.26\times10^{-15}$ for balanced inverses, $4.75\times10^{-15}$ for retained-subset inverses and $3.35\times10^{-14}$ for two-full-plane inverses over the selected random sample. Force-to-secular averages agree within $3.53\times10^{-17}$ in the chosen units. These are implementation residuals; they do not bound omitted orbital dynamics or observational error.

Exact algebra uses integers, rationals and radicals through SymPy. Floating-point tests state their tolerances locally rather than treating one universal tolerance as a physical precision. Seeded examples have their seeds in `code/test_orbital.py`. The Gaussian checks use broad fixed finite-sample acceptance tolerances, and no experiment is selected by whether it reproduces a desired inferred tensor.

### Inherited source replay and development record

The earlier gravity report and its two relevant Python source files are preserved byte-for-byte. The replay runs methods 01--20 and 34 of its verification class in a temporary directory. It reports 21 selected methods passed and matching before/after source hashes. That run excludes its planetary, light, cosmological and saved S301 analyses. The inherited methods share the same mathematical objects as parts of the new suite and are not independent experiments.

An initial development test failed because SymPy compared two differently expanded but equal matrices structurally. The test was corrected to simplify the difference. An output serializer also required conversion of NumPy integer counts to ordinary JSON integers. Those corrections changed neither the equations nor numerical acceptance tolerances. The first log and explanation remain in `audit/development_initial.log` and `audit/DEVELOPMENT_NOTES.md`. An exploratory symbolic eigenvalue routine did not support one radical matrix; the calculation instead uses the explicitly verified characteristic factorization in [[#^eq-char|Eq. (5)]].

## Sources, inspected scope and contribution boundary

The bounded predecessor review searched the actual tasks: orbital multipole inference from nodal/apsidal precession; spherical-design quadrature and harmonic-regression design; fusion-frame noise and erasures; matched counter-orbit cancellation; and covariance-aware linear estimation. The source register records URLs, dates and the part actually inspected. Failure to find the exact formula elsewhere is not a proof of historical priority.

  Primary source                                         Relevant antecedent                                                                    Inspection and use
  ------------------------------------------------------ -------------------------------------------------------------------------------------- ---------------------------------------------------------------------------------------------------------------------------------------------------------------
  Will (2008) [[#^ref-will2008|Will (2008)]]                                At least two stellar orbits proposed for spin and axis-related quadrupole inference.   Author abstract and bibliographic record inspected. Full-PDF routes failed in this session; no unseen detailed equation is used as a proof premise.
  Delsarte, Goethals and Seidel (1977) [[#^ref-delsarte1977|Delsarte et al. (1977)]]   Spherical-design theory.                                                               Institutional and journal metadata inspected; original full text not obtained. Historical attribution only; required moments are calculated directly.
  Haines (2025) [[#^ref-haines2025|Haines (2025)]]                            Exact spherical designs and optimal harmonic regression.                               Full author article, Sections 2--4 inspected. Our derivative readout and five-dimensional target are distinguished from the scalar harmonic-regression model.
  Kutyniok et al. (2009) [[#^ref-kutyniok2009|Kutyniok et al. (2009)]]                 Tight fusion frames, noise and subspace erasures.                                      Author preprint, Sections 2--3 inspected. Estimator, source prior and erasure conventions differ; no general optimality is transferred without proof.
  Iorio (2024) [[#^ref-iorio2024|Iorio (2024)]]                              Counter-orbit parity and matching controls in relativistic orbital tests.              Full article, Sections 2--3 inspected. Used to credit cancellation strategy, not to claim spin/frame separation or a practical new satellite experiment.
  Boyd and Vandenberghe (2004) [[#^ref-boyd2004|Boyd (2004)]]               Least-squares and experimental design; E-optimality.                                   Author-hosted book, least-squares and Section 7.5 inspected. The trace bound and nuisance formulas are specialized and proved here.
  Shields, Pass07 (2026) [[#^ref-shieldsPass07|Shields (2026)]]                Source moment, secular channels, kernel and six-axis inverse.                          Full project report and selected source code inspected and preserved. Earlier S301 values retain their source-reported, not freshly rerun, status.

The source-to-readout calculation and earlier kernel/balanced construction are inherited project results placed in one self-contained manuscript. The two-full-plane sensitivity spectrum, complete icosahedral erasure spectra, and matching/calibration controls develop that account. Standard spherical-design, fusion-frame, inverse and covariance methods retain their attribution. The combined scope may be useful as an explicit measurement-design classification; independent specialist review is still needed to settle its contribution relative to all relevant work.

The earlier programme's unrelated coefficient or microscopic-gravity arguments are not premises of the inverse theorem. The gravitational potential is declared directly. The paper therefore does not need a claim that another project has already established every physical interpretation in order for its own mathematical conclusion to be assessed.

## Reproduction and release state

A working reproduction uses Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0 and the Matplotlib version recorded in `audit/environment.json`. These are recorded executed versions, not claims that other versions fail. From the package root:

    python code/check_package.py
    python code/run_checks.py
    python -O code/run_checks.py
    python code/replay_inherited.py
    python code/generate_data.py
    python code/make_figures.py
    python code/build_papers.py

The build requires XeLaTeX, Biber and the fonts referenced by the unchanged house style. It uses a disposable build directory and retains build logs. Font binaries and external source PDFs are not distributed. Scientific runs, figure rebuilds and typesetting runs are different records; a regenerated package needs an updated manifest before byte verification is expected to pass again.

The published-output names here denote author-review PDFs, not a journal publication. The general companion checker verifies current file hashes and source structure; it cannot establish scientific validity, novelty, rights ownership or author approval. Public licensing and access review, Joseph Shields's final content approval, independent specialist review and clean local-PC reproduction remain separate gates. No DOI, submission, GitHub push or Zenodo deposit has been created.

The four figures have archived numeric inputs, generators, fixed captions and an explicit calculated-evidence category. A run record carries actual UTC time rather than a historical document date. The package manifest excludes itself and includes all delivered source, report, data and audit files. Previous manuscripts, the textbook and original archives remain unchanged.


## References

- **will2008** — Clifford M. Will. **Testing the general relativistic “no-hair” theorems using the galactic center black hole Sgr A***. *The Astrophysical Journal Letters*. 674, L25-L28. 2008. [DOI](https://doi.org/10.1086/528847).
^ref-will2008
- **delsarte1977** — Philippe Delsarte, Jean-Marie Goethals, Johan Jacob Seidel. **Spherical codes and designs**. *Geometriae Dedicata*. 6, (3), 363-388. 1977. [DOI](https://doi.org/10.1007/BF03187604).
^ref-delsarte1977
- **haines2025** — Linda M. Haines. **Optimal designs for spherical harmonic regression**. *Statistical Papers*. 66. 2025. [DOI](https://doi.org/10.1007/s00362-024-01630-5).
^ref-haines2025
- **kutyniok2009** — Gitta Kutyniok, Ali Pezeshki, Robert Calderbank, Taotao Liu. **Robust dimension reduction, fusion frames, and Grassmannian packings**. *Applied and Computational Harmonic Analysis*. 26, (1), 64-76. 2009. [DOI](https://doi.org/10.1016/j.acha.2008.03.001).
^ref-kutyniok2009
- **iorio2024** — Lorenzo Iorio. **Using the difference of the inclinations of a pair of counter-orbiting satellites to measure the Lense–Thirring effect**. *Universe*. 10, (12). 2024. [DOI](https://doi.org/10.3390/universe10120447).
^ref-iorio2024
- **boyd2004** — Stephen Boyd, Lieven Vandenberghe. **Convex optimization**. *Cambridge University Press*. 2004. [DOI](https://doi.org/10.1017/CBO9780511804441).
^ref-boyd2004
- **shieldsPass07** — Joseph Shields. **One source, several gravitational readings**. 2026.
^ref-shieldsPass07
---

**Parent:** [[PUB06 - Quadrupole Recovery from Orbital Precession]]
