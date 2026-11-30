---
title: "Number Ocean — Verification Supplement"
paper_id: PUB01
author: Joseph Shields
version: "1.0c"
date: 2026-10-19
content_type: verification-supplement
status: private-working-supplement
tags: [continuance, scientific-paper, pub01, verification]
---

# Number Ocean — Verification and Citation Supplement

**Working PDFs:** [[PUB01 - Working PDF and build evidence|Open the matched 19 October edition 1.0c paper and supplement]].

## S1. What this record certifies

This supplement accompanies private working edition 1.0c of *Number Ocean: A Quotient--Remainder Engine for Dynamics, Recurrence and Recovery*. The main paper gives the derivations. This document records their executable checks, the exact domains tested, the role of each public reference, and the source files needed to reproduce the archived delivery and current working edition.

**Formal proof and parent identity.** All eleven numbered PUB01 results are Lean checked within their declared finite-state and algebraic models; the proof package identifies each bound statement and readable proof. The complete-cycle spectral result checks its stated signal operator and singular-value bounds; the stronger intermediate equality of individual singular values with multiplier magnitudes is not separately formalized. Independent mathematical review remains open. The matched working parent is `PUB01 - Working manuscript 2026-10-19 1.0c.pdf`, SHA-256:

> `034411f0e0a53f79e922888397fa5b04def8cb71013083a4c076562b7f1c7d21`

The 64-method execution below belongs to the preserved delivered source edition; this working PDF build did not rerun those tests.

> **Archived source-edition execution: 64 distinct test methods passed.**
>
> The nine publication-specific methods also passed under optimized Python. This second run is a robustness check, not nine additional methods.

| Suite | Methods | Archived result |
| --- | --- | --- |
| Number Ocean law book v0.4 | 24 | All passed |
| Integrated arithmetic audit v0.5 | 15 | All passed |
| Continuance carrier/integration bridge | 16 | All passed |
| Publication-specific checks | 9 | All passed |
| Total distinct methods | 64 | No failures or errors |

The portable runner executes the preserved suites in a temporary workspace. It verifies source hashes before running and writes new logs separately. Its final result is `audit/reproduction/summary.json`. The original inputs remain unchanged.

### Three kinds of evidence

**Exact arithmetic.** Integer equalities, divisibility, finite permutations, rational fractions, word sets and state fibres are checked without floating-point rounding. A checked finite range is stated as a range, not used in place of the general proof.

**Symbolic algebra.** SymPy verifies selected polynomial identities, quadratic powers and spectral root factors exactly. The inherited carrier suite also checks the geometric recovery and symbolic pendulum identities attached to Continuance's source lineage.

**Numerical signals.** Fourier transforms check the explicit transfer formula and its inverse within recorded tolerances. The main paper proves the formula independently of those tolerances.

**Execution environment.** Python 3.13.5; NumPy 2.3.5; SymPy 1.14.0; Linux x86_64. The complete platform and XeLaTeX identifiers are in `audit/ENVIRONMENT.json`. No network access is needed to run the mathematical tests.

## S2. Proof, source and implementation map

The numbers below refer to the shared theorem/proposition/corollary sequence in the main paper. P01--P09 denote the nine methods in `code/test_paper.py`. Public reference numbers are those of the main bibliography. These sources provide the established mathematical setting; the specialized formulas and proofs are written in the paper itself.

| Result | Exact subject | Source interface | Checks |
| --- | --- | --- | --- |
| 1 | Composition and quotient balance | Euclidean division; background [1]. Complete expansion given in §2. | P01; v0.4 |
| 2 | Polynomial evaluation, normal form, kernel and image | Evaluation map [2]; congruence counts [1]. Proof specializes these to $T(r)=\beta r$. | P02; v0.5 |
| 3 | First-valid-step criterion | Prime valuations applied to the residual from Result 2; explicit proof in §3.1. | P02; v0.5 |
| 4 | Synchronization of component mirrors | Orders [3] and CRT [4]. Local reachability and equal powers of two are both retained. | v0.5 |
| 5 | Word and joint-readout recovery | Division intervals and Bézout coefficients [1]; all inverse domains specified. | P03, P08; v0.5 |
| 6 | Coarsest future-sufficient state | Future equivalence [5]; finite refinement [6]. Direct state/readout proof in §7. | P08; bridge |
| 7 | Deterministic projected word graph | Separating digit words and Result 5; graph/language background [9]. | P03; v0.5 |
| 8 | Carry-to-digit transfer | Two substitutions of the quotient--remainder identity; derivation in §8. | P04; v0.5 |
| 9 | Spectral transfer, inverse and conditioning | DFT shift convention [7]; nonvanishing transfer factor proved in §9. | P05; v0.5 |
| 10 | Quadratic multiplication and repeated powers | Quotient algebra [2]; recurrence background [10,12]. Coefficient proof in §11. | P09; bridge |
| 11 | Dual-root recovery and triangular repair | Bézout/invertibility [1] applied to the explicit quadratic carrier; proof in §11.2. | P06; bridge |

### Additional constructions

The rational generating function in §10 is derived by summing successive cycle copies. Reference \[10\] supplies generating-function background. The complete-word construction uses the standard de Bruijn graph, with the original binary example credited to de Bruijn \[8\]. Continued-fraction pair transformations are linked to \[11\] and tested through their determinants.

The transformation inventory in §5 also includes direct proofs of additive cross-denominator maps, commuting affine maps and graph-only symmetries. The corresponding inherited tests independently reproduce the saved arithmetic atlases rather than checking only the examples drawn in the paper.

## S3. Finite scopes and figure provenance

| ID | Executed input domain | Recorded scope |
| --- | --- | --- |
| P01 | $2\le q\le64$; bases $2,3,5,10$; all remainders; multipliers $1,2,7,10$; word widths $1,2,3$. | 33,264 composition cases |
| P02 | $2\le q\le60$; bases $2,3,10$; five specified polynomials; starts in $\{0,1,\lfloor q/2\rfloor,q-1\}$. Kernel counts use all remainders. | 3,495 onset cases |
| P03 | Complete base-ten nonzero orbit modulo 1553; words of widths 1--8; all remainders for four-digit inversion. | 1,552 cycle states; 1,553 inverses |
| P04 | All starting states modulo 89, 43 and 79; coefficients $(1,1)$, $(1,1,0)$ and $(1,2)$. | 211 starting states |
| P05 | Six base/modulus systems; widths 1--4; five exact centered-polynomial checks for binary modulus 65. | 24 DFT cases; 5 exact gcds |
| P06 | $2\le q\le40$, $0\le\kappa\le3$, every modular root and every pair; plus all modulo-89 pairs. | 152 systems; 95,192 + 7,921 pairs |
| P07 | Bases $2,3,10$; $2\le q\le50$; all states; binary complete-word examples of orders 3 and 4. | 3,822 fraction checks |
| P08 | Every two-update map pair and binary output on two and three states; every starting-state pair. | 5,896 systems |
| P09 | $-3\le\kappa\le3$; powers 1--19; small integer pairs for oriented area; a seven-quotient matrix path. | 133 power identities |

### Inherited scans, freshly rechecked

The v0.5 execution independently rechecked all 3,588 base/modulus regime entries and regenerated all 1,423 polynomial--modulus rows. It also rechecked 118,593 carry cases, 121,134 onset cases and 5,991 invariant word partitions. These counts describe tested instances, not independent laws. Their precise ranges remain in the preserved scripts and fresh JSON summaries.

### The five main-paper figures

Figure 1 is the exact modulo-178 sequence, drawn directly from its stated transitions. Figure 2 reads `data/language_1553.csv`. Figure 3 reads `data/spectrum_65.csv`. Figure 4 draws the cyclic windows of de Bruijn's eight-bit example. Figure 5 draws the two-root recovery square. All are vector graphics defined in `source/paper.tex`; none is an illustrative image substituted for calculated data.

The numerical table in §8 reads the same sequence recorded in `data/carry_89.csv`. Running P03--P05 regenerates all three CSV files. The source archive keeps the original displayed tables and fresh rerun tables separately.

## S4. Citation audit

The bibliography contains **12 public sources and 3 unpublished research inputs**. It distinguishes original articles, primary course notes and author-written expositions. A source supports the stated local method or precedent; it is not presented as external endorsement of the Number Ocean programme.

| Ref. | Source and locator | Inspected role |
| --- | --- | --- |
| [1] | Lee/Kumar, Lecture 5, pp. 1--3 | Official MIT notes on congruences and CRT; course page confirms the notes' collaborative authorship. |
| [2] | McKernan, Lecture 21, pp. 1--2 | Polynomial evaluation and universal property, Lemmas 21.3--21.5; official PDF inspected. |
| [3] | Conrad, *Orders of Units*, §§2--4 | Author-hosted order and modular-unit notes. No publication date is invented. |
| [4] | Conrad, *CRT*, §§2--4 | Author-hosted component reconstruction and congruence notes. |
| [5] | Nerode, 1958, p. 543 | Publisher metadata and indexed original text, including Lemma 2 on intrinsic states. Direct complete-PDF retrieval was unavailable. |
| [6] | Terman, MIT 6.004, 2017 | Annotated *Equivalent States* discussion and finite-state refinement. |
| [7] | Oppenheim, Lecture 9, pp. 9.1--9.3 | Original DFT lecture notes and circular-shift image. The date 2011 refers to the OCW release. |
| [8] | de Bruijn, 1946, p. 758 | Repository metadata and original scanned paper inspected. The displayed binary word is credited explicitly. |
| [9] | Climenhaga, 31 March 2015 | Author exposition on word languages and approximating de Bruijn graphs; not relabelled as a journal paper. |
| [10] | Lee/Kumar, Lecture 16, pp. 1--3 | Generating functions, characteristic roots and repeated-root recurrence background. |
| [11] | Lee/Kumar, Lecture 18 | Continued-fraction definitions and convergent-fraction machinery in the official notes. |
| [12] | Lee/Kumar, Lecture 15, pp. 4--5 | Linear recurrences and characteristic-polynomial setup. The quotient-ring construction is derived in the present paper. |

**Research inputs \[13--15\].** The v0.4 and v0.5 manuscripts, and the new mathematical leaves of Continuance 1.10, are source lineage rather than independent external validation. Their unpublished status and analytical assistance are stated in the bibliography.

Clickable source links are in the main paper. supplies reusable BibTeX entries, while and in the same directory retain per-citation verification details and the exact scope of source access.

## S5. Exact endpoints and numerical acceptance

### The spectral check is not a numerical definition of zero

For each tested pure cycle and word width, the implementation computes $$\epsilon_{k}=\frac{\max_j|\widehat W_{k,j}-H_{k,j}\widehat r_j|}
{\max\{1,\max_j|\widehat W_{k,j}|\}},\qquad
H_{k,j}=\frac{\beta^k-e^{2\pi ijk/L}}q.$$ All 24 publication cases satisfy $\epsilon_k<2\times10^{-12}$. The maximum observed residual was $7.73\times10^{-16}$. Inverse-transform recovery uses absolute tolerance $10^{-9}$ and relative tolerance $10^{-12}$. The transfer-factor bounds use a scale-aware envelope $10^{-12}\max\{1,(\beta^k+1)/q\}$.

For binary modulus 65, form the integer centered-signal polynomial $$F(z)=\sum_{n=0}^{11}\left(12v_n-\sum_{a=0}^{11}v_a\right)z^n.$$ For the remainder sequence and each sliding width 1--4, exact symbolic computation gives $$\operatorname{monicgcd}\bigl(F(z),z^{12}-1\bigr)=z^6-1.$$ This verifies the stated roots without applying a floating-point threshold. The general spectral-zero equivalence is proved by the nonvanishing factor $H_{k,j}$ in the main paper.

### Specific boundary cases retained in the proofs

**Mirror endpoints.** At $q=2$, the nonzero state is already its own mirror. At a nonzero divisibility boundary the two complementary word values sum to $\beta^k$, not $\beta^k-1$. Equation (6) includes the exact indicator correction.

**Words and real limits.** The all-maximal recurring word represents the alternative expansion of 1, not a greedy fractional state in $[0,1)$. Infinite prefix intervals are closed before applying nested-interval uniqueness; the greedy convention resolves endpoint duplications.

**Resolution and sampling.** A sliding block at every original state retains the cycle index. Decimating the trajectory is a different operation. A short word need not identify its state, even when its complete cycle signal is invertible.

**Coupled readings.** Reading $3r$ and $4r$ simultaneously modulo 12 recovers $r$; applying the same multipliers sequentially gives zero. Modulo 5 the two quadratic roots coincide, but retaining $(r,f)$ recovers all 25 coefficient pairs.

**Development trace.** One preliminary floating-point bound assertion used an absolute envelope smaller than a floating-point spacing at the tested scale. It was replaced by the explicit scale-aware criterion above; the diagnostic is preserved in . No exact theorem or source datum changed.

## S6. Reproduce and preserve the source

### Mathematical checks

From the extracted package directory, install the two test dependencies and execute:

    python -m pip install -r requirements.txt
    python code/reproduce.py

The runner checks the input manifest, copies the preserved suites into a temporary workspace, runs all four suites, then repeats the nine publication checks with `python -O`. Its output directory is . The companion JSON files contain method counts, exact instance counts, tolerances, residuals and environment metadata. No external account or service is required.

To run only the new paper checks and regenerate the three plotted/example tables:

    python code/test_paper.py
    python -O code/test_paper.py

These direct commands update the paper's own and outputs. They do not edit archived inputs.

### Typesetting

The preserved delivered v1.0 source uses Linux Libertine O, Inter, DejaVu Sans Mono and Latin Modern Math. The tracked working 1.0c edition uses bundled Libertinus Serif, Sans, Mono and Math fonts because the delivered fonts are unavailable on this machine; the Tectonic build and source hashes are recorded in the working-edition receipt. Font files are not distributed. To rebuild the preserved v1.0 edition with XeLaTeX and the required fonts and packages:

    cd source
    xelatex -interaction=nonstopmode -halt-on-error paper.tex
    xelatex -interaction=nonstopmode -halt-on-error paper.tex
    xelatex -interaction=nonstopmode -halt-on-error supplement.tex
    xelatex -interaction=nonstopmode -halt-on-error supplement.tex

Two passes resolve citations and internal links. The text companion is secondary; the LaTeX source is authoritative for equations, figures and page layout.

### Version custody

The 22-law branch is recovered from the *source_complete_zip* snapshot inside the v0.5 research archive. The 27-law branch is kept separately from its *source_research_zip* snapshot. This avoids treating a later attachment with the same basename as an identical earlier version. The selected v0.5 source and Continuance 1.10 new-leaves source are also retained.

gives the originating archive, member path, byte count and SHA-256 hash for every preserved input. Fresh rerun outputs live separately. hashes the delivered files; it excludes itself to avoid a recursive hash dependency.

The Continuance Reader is unchanged. Its connection appears only in the closing section of the independent paper.


**Parent:** [[PUB01 - Number Ocean]]
