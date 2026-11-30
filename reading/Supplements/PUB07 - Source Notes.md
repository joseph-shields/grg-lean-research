---
title: "A Global Consistency Test for Reciprocal Radiation Cosmologies — Verification Supplement"
paper_id: PUB07
author: Joseph Shields
version: "1.4.1"
date: 2026-10-05
content_type: source-notes
status: author-review
tags: [continuance, scientific-paper, pub07, verification]
---

# Reciprocal Radiation Consistency — Source Notes

# Primary-source note — 5 October 2026

This note records the sources used for the focused paper. It is not an exhaustive priority search, nor a claim of novelty established by absence of search results.

## 1. Matching prescription and fixed point

O. Markwell and C. Stevens, *Toward fixing a framework for conformal cyclic cosmology*, General Relativity and Gravitation 55, 93 (2023).

DOI: https://doi.org/10.1007/s10714-023-03142-3
Published full text: https://link.springer.com/article/10.1007/s10714-023-03142-3
Preprint: https://arxiv.org/abs/2212.06914

Checked the published equations (10)–(14), including the alternative normalizations and same-parameter condition. The derivation in the focused paper absorbs the gravitational coupling into `m = kappa rho a^4` and uses one consistent mostly-plus convention. The source's adjacent indexing/iteration prose is not used as proof of the recurrence solution; the product invariant and iteration are calculated directly.

## 2. Radiation equation and parameter-preserving alternative

P. Tod, *The equations of Conformal Cyclic Cosmology*, General Relativity and Gravitation 47, 17 (2015).

DOI: https://doi.org/10.1007/s10714-015-1859-7
PDF checked: https://arxiv.org/pdf/1309.7248

Section 3, PDF page 4, gives the radiation Friedmann equation (8), signed reciprocal scale factor, normalization `c1 = (Lambda/m)^(1/4)`, and bridge curvature. The page was also inspected as a rendered image. Tod is credited for this alternative; it is not attributed to the present paper.

## 3. Critical radiation histories

H. Friedrich, *Cosmologies with positive lambda: hierarchies of future behaviour*, Philosophical Transactions of the Royal Society A 382, 20230044 (2024).

DOI: https://doi.org/10.1098/rsta.2023.0044
Author preprint: https://arxiv.org/pdf/2306.01564
Published article: https://pmc.ncbi.nlm.nih.gov/articles/PMC10788157/

Section 1, Eq. (1.6) and cases (i)–(iii), classify the pure-radiation inverse-scale polynomial. Case (ii) is the double-root threshold and its separate asymptotic/bang histories. The notation corresponds to `R[h] = 6k` and `rho_* = m`, so `R[h]^2 = 16 rho_* Lambda` is the same condition as `m Lambda = 9 k^2 / 4`.

This is why the focused paper does not claim discovery of the threshold or its branch classification. It supplies the explicit compatibility argument and verifies the relevant solutions.

## 4. Historical context

A. S. Eddington, *On the Instability of Einstein's Spherical World*, Monthly Notices of the Royal Astronomical Society 90, 668–678 (1930).

DOI: https://doi.org/10.1093/mnras/90.7.668
Publisher record: https://academic.oup.com/mnras/article/90/7/668/967821

Used for historical attribution to the classical Einstein-static instability, not as a source for the specific modern CCC recurrence or a claim that Eddington derived the present radiation compatibility test. Publisher metadata were checked; Friedrich provides the directly inspected radiation classification.

## 5. Dust is not invariant under positive scale-factor inversion

U. Camara da Silva, A. L. Alves Lima and G. M. Sotkov, *Scale factor duality for conformal cyclic cosmologies*, JHEP 2016(11), 090 (2016).

DOI: https://doi.org/10.1007/JHEP11(2016)090
PDF checked: https://arxiv.org/pdf/1604.08032

The source identifies the dust/domain-wall and radiation/cosmological-constant pairings. The focused paper rederives the powers and separately checks the signed substitution. This is a homogeneous source-scaling identity, not evidence for microscopic matter conversion.

## Provenance limits

No 2025–2026 speculative competitor is required by the focused argument. The paper does not claim an exhaustive literature search or that no one has previously combined these ingredients. Proof validity, physical relevance and originality are different questions.


## Focused v1.4 source verification — 5 October 2026

The published Markwell–Stevens HTML and PDF text were compared with arXiv:2212.06914v2. The relevant **journal** equation numbers are unchanged: (12) is the coefficient map, (13) is the fixed-point product, (14) is the recurrence, and (15) is the following iteration passage. Section 2.2 explicitly attributes off-fixed-point runaway to an unstable bifurcation. This attribution is now in Section 3.2 of the manuscript.

The journal text immediately after Eq. (15) prints `m lambda = (4/9) k^2`. This conflicts with its Eq. (13), its recurrence (14), and direct substitution. The latter give `9 k^2 / 4`; the focused paper keeps that value and includes a short source-correction footnote. No inference in the paper is based on the inconsistent printed factor.

**Scope:** Tod's Introduction defines aeons by a Big Bang and a future conformal endpoint. His Section 1 also says radiation is assumed at least near future infinity. Markwell–Stevens Sections 1–2 expressly use a bandage region. The focused paper accordingly tests the exact radiation model *when assigned to the entire history*, without attributing a global result to a merely local approximation. A failed whole-history interpretation does not refute local conformal matching.

**Friedrich case (iii):** Section 1 of arXiv:2306.01564v2, PDF page 5, Eq. (1.7), explicitly uses `omega = -1/Omega` near the end described as a Big Crunch in the preceding physical chart. The reciprocal quartic interchanges `lambda` and `rho_*`. Its constant term is `rho_*/3 > 0`, so a selected first-order branch is smooth and nonzero at `omega = 0`. The supercritical inequality `R[h]^2 < 16 rho_* lambda` is unchanged by the swap. This is a relevant pre-existing homogeneous reciprocal extension. It is **not** itself Tod's parameter-preserving normalization, and it does **not** impose equal bridge and physical scalar curvature. Section 5 now makes this distinction explicit.

The new critical branch-exchange formulas are derived directly from the displayed equations, not attributed to a claim of priority. See `BRANCH_EXCHANGE_CHECK.md` and the added exact tests. The manuscript's original numbered equations (1)–(28) are retained; the additional explicit bridge formulas are unnumbered.

Primary records for this pass:
- Published Markwell–Stevens article: https://link.springer.com/article/10.1007/s10714-023-03142-3
- Published PDF text: https://link.springer.com/content/pdf/10.1007/s10714-023-03142-3.pdf
- Markwell–Stevens arXiv v2: https://arxiv.org/pdf/2212.06914v2
- Tod: https://arxiv.org/pdf/1309.7248
- Friedrich: https://arxiv.org/pdf/2306.01564

This targeted verification does not assert exhaustive priority or external referee approval. Browser text retrieval was available for all these central passages; the Tod Section 3 page was additionally rendered by the browser. Browser screenshot retrieval failed for the Markwell–Stevens journal PDF and Friedrich PDF in this pass, so no visual-source-render verification is claimed for those two PDFs. The generated manuscript itself was rendered and inspected locally on every page.


## Abstract-only v1.4.1 verification — 5 October 2026

### Scope of the manuscript change

The only prose change is one sentence in the abstract. It now states that the local reciprocal map exchanges the two critical branches, while each history lacks one required endpoint. The edition label is updated from 1.4 to 1.4.1. The entire source from the first numbered section to the end of the document is byte-for-byte unchanged. All mathematical statements, hypotheses, numbered equations, proofs, citations and bibliography entries are unchanged.

### Eddington (1930): primary text inspected

The Oxford publisher record confirms the article's title, author, journal, volume, pages and DOI. A scan of the original paper hosted by the University of Pittsburgh was inspected visually, including printed pp. 668, 669 and 672.

- On p. 668, Eddington states the Einstein universe's instability and credits Lemaître's earlier equations.
- On p. 669, he gives the homogeneous evolution and acceleration equations.
- On p. 672, he distinguishes three matter-dominated cases. His critical case coalesces two roots and takes logarithmically infinite time to approach the equilibrium radius.

This verifies the paper's limited historical attribution to Einstein-static instability and related emergent histories. It is not a claim that Eddington proved the present radiation-CCC compatibility result. The radiation-specific classification remains attributed to Friedrich.

Primary records:
- https://doi.org/10.1093/mnras/90.7.668
- https://academic.oup.com/mnras/article/90/7/668/967821
- Original-paper scan inspected: https://sites.pitt.edu/~jdnorton/teaching/Einstein_graduate/2590_Einstein_2015/pdfs/Eddington%20MNRAS%201930%20Instability.pdf

### Camara da Silva, Alves Lima and Sotkov (2016): primary equations checked

The Springer publication record confirms JHEP 2016(11), article 090 and DOI 10.1007/JHEP11(2016)090. The author preprint arXiv:1604.08032v3 was inspected using its parsed mathematical text.

- Eq. (1.2a) gives conformal-time scale-factor inversion.
- Eq. (1.2c), on printed p. 3, states w + w_tilde = -2/3.
- Eqs. (1.4)–(1.5) explicitly pair ordinary dust with a reciprocal component whose density scales as 1/a, and pair radiation with a cosmological constant.

Thus dust w=0 maps to an effective w=-2/3 component in the stated scale-factor-duality description. This supports the manuscript's attribution. It is not a proof of microscopic dust-to-wall conversion or a general positivity-preserving signed CCC continuation.

Primary records:
- https://doi.org/10.1007/JHEP11(2016)090
- https://arxiv.org/abs/1604.08032
- Text inspected: https://arxiv.org/pdf/1604.08032

### Supplied script inspected and rerun

`verification_checks.py` is byte-for-byte the script distributed with v1.4, not a newly generated replacement. It was read before execution and rerun with SymPy 1.14.0. All 34 scoped checks passed with zero symbolic residuals. The results are provided as `verification_results.json`.

The script checks explicit identities, branch substitutions, coefficient maps and constructed diagnostics. It does not computationally prove the complete global endpoint theorem: the integral/branch argument remains an analytic proof in the manuscript. A successful run is not observational validation or proof-assistant certification.

The metadata in the unchanged script and results still identifies v1.4, deliberately: v1.4.1 changes no mathematics.

### Render and preservation check

The revised PDF contains 11 pages. The final compiler log has no warnings, unresolved references, overfull boxes or missing-glyph diagnostics. Both PDFs were rendered using PDFium; a separate numeric-order PyMuPDF comparison confirms that only pages 1 (edition label) and 2 (abstract) differ. Pages 3–11 are pixel-identical in that comparison. The two changed pages were visually inspected.

This pass verifies the two previously unchecked historical/duality references and reruns the supplied tests. It does not repeat an exhaustive literature search, claim originality, or claim external referee approval. The earlier source-note sections above record the previous verification scope.


**Parent:** [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies]]
