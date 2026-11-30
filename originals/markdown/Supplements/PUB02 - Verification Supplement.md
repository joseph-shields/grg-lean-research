---
title: "Scheduled Scalar Recovery and Error Correction for Modular Recurrences — Verification Supplement"
paper_id: PUB02
author: Joseph Shields
version: "0.1"
date: 2026-10-11
content_type: verification-supplement
status: author-review
tags: [continuance, scientific-paper, pub02, verification]
---

# Scheduled Scalar Recovery and Error Correction for Modular Recurrences — Verification Supplement

This supplement binds the manuscript's results to its proof locations, exact computations, source comparison and reproducible files. It is not a separate claim that numerical checks establish the infinite families. Those families are proved in the parent paper.

## The object being verified

The state is $(a,f)\in(\mathbb Z/q\mathbb Z)^2$, with integer $q\geq2$ and $\kappa\geq1$. The update is $U_\kappa(a,f)=(f,a+\kappa f)$. A record consists of the first coordinate at a nonempty list of distinct, known, nonnegative update indices. The implementation accepts any ordering of those distinct indices and preserves the correspondence between indices and readings; the paper writes the list increasingly for convenience.

The fibre theorem counts preimages of *attained* records. A non-injective schedule does not make every proposed word attainable. The distance is the minimum separation of records of distinct *states*; it is zero when the encoding is non-injective, even if deleting duplicate words would leave a positive ordinary code distance. These conventions are part of the tested object.

Substitutions change residue symbols at unknown positions. Erasures retain the positions of missing readings. The bound does not cover unknown time labels, clock drift, unknown $q$ or $\kappa$, analogue perturbations, quotient digits, or a changed evolution law. Such a change requires another theorem, not a renamed application of this one.

### Parent identity

The parent PDF is `Scheduled_Scalar_Recovery_v0.1.pdf`. Its SHA-256 digest is

> `6bf0fcf0180efd3be5dc96f531e488a0a378d36d38285813cc003b663bd41640`

The source and bibliography digests are in `audit/parent_manuscript.json`. The package-wide manifest additionally binds the source, figures, data and execution records. No DOI, submission, peer review or external replication is asserted by these identifiers.

## Proof and evidence map

The parent contains eleven numbered mathematical results. The numbering below is the parent numbering, not an independent supplement theorem sequence. The eight inherited semantic identities are preserved in the machine-readable ledger; several smaller lemmas can belong to one inherited result family.

  Parent result     Statement and proof job                                                                                                      Dedicated checks / provenance
  ----------------- ---------------------------------------------------------------------------------------------------------------------------- ------------------------------------------------------------------------------------------
  Lemma 2.1         Companion powers, row determinants and strong divisibility. The all-index proof uses the recurrence and Euclidean descent.   --03; P08/A08-CARRIER and P08/A08-FIBRE.
  Theorem 2.2       Exact scheduled fibre size and Bézout inverse. All supplied readings are checked after reconstruction.                       --07, 21; P08/A08-FIBRE and P08/A08-TRIPLE.
  Corollary 2.3     Gcd of time lags; permanent uniform-strobe ambiguity.                                                                        --05, 08; P08/A08-STROBE.
  Proposition 3.1   Sensor determinant obstruction and conjugacy by $B_\ell=uI+vU$.                                                              --10, 23; P08/A08-SENSOR.
  Lemma 4.1         Prime projective period, zero indices and repeated-root cases.                                                               ; supporting part of P08/A08-DISTANCE.
  Lemma 4.2         Minimum support attained in an order-$p$ subgroup.                                                                           --13, 15; supporting part of P08/A08-DISTANCE.
  Theorem 4.3       Exact arbitrary-schedule state separation and a distance-attaining witness.                                                  --13; P08/A08-DISTANCE.
  Corollary 4.4     Radical invariance of separation, not fibre cardinality.                                                                     --16; P08/A08-DISTANCE.
  Theorem 5.1       Consecutive acquisition attains the fixed-sensor worst-case optimum.                                                         ; P08/A08-OPTIMAL.
  Corollary 5.2     Occupancy characterization of every optimal schedule.                                                                        Exhaustive schedule comparisons plus direct consequence of Theorem 4.3; P08/A08-OPTIMAL.
  Theorem 5.3       Uniform correction exactly when $2e+s<d$; constructive failure at the boundary.                                              --20, 22; P08/A08-DAMAGE.

The general proofs do not depend on a finite search bound. The sensor conjugacy and the characterization of all optimal schedules are made explicit in this manuscript as direct consequences of the existing argument. They are not recorded as new empirical evidence or as additional independent foundational assumptions.

## What was actually executed

The dedicated suite has **26 named methods**. All passed under normal and optimized Python. Optimized execution is a second invocation of the same methods, not 26 additional results. The source uses explicit exceptions and `unittest` assertions; its checks do not disappear with Python's optimization flag.

The source implementation evaluates recurrence coefficients by integer fast doubling. The independent small-case checks instead iterate the pair and construct row products directly. Complete state enumeration provides another comparison for fibre cardinalities and support minima. These implementations share the stated mathematical model and were developed within the project; they are not independent external replication.

  Methods    Checks and declared domain                                                                                                                                      Actual count
  ---------- --------------------------------------------------------------------------------------------------------------------------------------------------------------- ------------------------------------------------------------------------------------------------------
  --03       $q=2,\ldots,35$, $\kappa=1,\ldots,5$, indices through 30 for rows; exact determinants; strong divisibility for $\kappa=1,\ldots,4$ and indices $0,\ldots,80$.   ,270 rows; 975 determinants; 26,244 gcd comparisons.
  , 12       $q=2,\ldots,24$, $\kappa=1,2,3$, nine declared schedules each. Enumerate all $q^2$ states for fibres and all $q^2-1$ nonzero differences for separation.        systems per task; 132,273 state records and 131,652 difference records.
  --08       Seeded irregular inverses, all modulo-30 triples, three pairwise ambiguities and five-step schedules with a time-six repair.                                    ,224 injective inverses; 900 triples; 3 pair cases; 120 strobe/repair checks.
  --10, 23   Sensor criterion for every sensor modulo $2,\ldots,12$ and $\kappa=1,2,3$; seeded unit-sensor conjugacies; the modulo-89 eigen-sensor.                          ,947 sensor systems; 538 conjugacy cases; 80 blind-time readings.
  , 13       Primes through 103, $\kappa=1,\ldots,8$; zero indices through three projective upper bounds. Separate seeded witnesses for arbitrary schedules.                 ,984 zero-index checks; 1,500 distance attainers.
  --16       All schedules of sizes 1--6 in $\{0,\ldots,10\}$ for five $(q,\kappa)$ pairs; radical invariance; modulo-5/25 count contrast.                                   ,425 schedules; 534 radical comparisons; 2 prime-power cases.
  --19       Every five-erasure position set for four modulo-30 states; seeded two-substitution and mixed one-substitution/three-erasure records.                            erasure decodings; 180 substitution decodings; 180 mixed decodings.
  --24       Exact ambiguity at the boundary; inconsistent records; candidate cap; invalid indices, moduli, symbols and budgets.                                             sharp ambiguity cases; 2 inconsistent cases; 2 work/ambiguity controls; 10 invalid-request controls.
  --26       Complete-period predecessor codes at primes 7, 11 and 19; all four-symbol words modulo 2--7 for $\kappa=1,2$.                                                   weight distributions; 9,350 syndrome word comparisons.

The five pairs in the scheduling sweep are $(6,1)$, $(10,1)$, $(30,1)$, $(30,2)$ and $(15,3)$. The seeds are fixed separately in methods 05, 10, 13, 18 and 19: respectively 2026101005, 2026101010, 2026101013, 2026101018 and 2026101019. Full ranges and counters are executable in `code/test_recovery.py` and recorded in the two test JSON files.

### The inherited replay is a separate scope

Nineteen selected methods from the unchanged Pass08 test source also passed. These are methods 01--18 and 35 of `ArithmeticChecks`: the modular carrier, scheduled inverse, sensor, distance and damage checks. The source files are preserved under `provenance/pass08/`. Their hashes match the corresponding Pass08 archive members.

The Collatz methods, external large scans and the original Number Ocean 64-method reproduction were *not* rerun for this manuscript. Those belong to their existing packages and recorded executions. The 19 inherited methods overlap the dedicated suite mathematically, so the two counts must not be presented as 45 independent discoveries.

## Three inspectable controls

### Recovery needs every retained relation

At $q=30$, $\kappa=1$, the rows at indices $0,3,8$ give 

$$
y_0=a,\qquad y_3=a+2f,\qquad y_8=13a+21f.
$$

 The pairwise fibre sizes are $2,3,5$, whereas the joint fibre is one. The exact inverse $f=y_8-10y_3-3y_0$ is checked on every one of the 900 states. The record $(0,0,1)$ is inconsistent: its first two values require $2f=0$, but neither permitted $f$ has $21f=1$ modulo 30. Both exact reconstruction and the bounded decoder reject it.

### The corruption boundary has a witness

The states $(0,0)$ and $(0,15)$ differ in exactly six of nine consecutive readings. The received word $(0,15,15,0,15,0,0,0,0)$ lies within three substitutions of each. An ambiguity exception is therefore the correct result. Erasing the same six nonzero positions also prevents recovery. The test is not relying on a decoder's accidental failure: the two mathematical candidates are explicitly supplied.

### The same count can hide different acquisition problems

A five-step schedule retains a five-state fibre modulo 30 no matter how many samples are appended. A reading at time six removes it. By contrast the sensor $(1,10)$ modulo 89 is an eigen-reading and cannot be repaired by timing alone. The tests exercise both cases; the source theorem explains why their repairs differ.

## Comparison with predecessors

The mathematical contribution is a schedule-specific classification, not the invention of recurrence codes, modular observability or the Hamming bound. The most direct overlap found is Koroglu, Ozbek and Siap's finite-field Fibonacci construction [[#^ref-koroglu2017|Koroglu et al. (2017), Section 2]]. Our complete-period modulo-11 generator is their Example 2.13. Their prime-period cases are recomputed as controls rather than presented as new codes. The present theorem allows composite moduli and arbitrary labelled subsets of acquisition times, counting ambiguity and separation together.

The other external sources have limited, explicit roles: ring observability supplies the injective-map formulation [[#^ref-hermida2021|Hermida-Alonso et al. (2021), Definition 3.1]]; sampled observability supplies the schedule-sensitive context [[#^ref-jungers2016|Jungers et al. (2016), Sections II--III]]; rank-of-apparition terminology is attributed to the historical Fibonacci literature [[#^ref-vinson1963|Vinson (1963), p. 37]]; and the distance-to-damage step is attributed to coding theory [[#^ref-grs2014|Guruswami et al. (2014), Proposition 1.4.1 and Exercise 1.8]]. The paper proves the specific results without making access to an unpublished source a logical prerequisite.

The literature search checked publisher and author-hosted sources for combinations of Fibonacci/Lucas recurrence codes, arbitrary sampling, ring observability, data losses and Hamming distance. The 2017 paper's relevant full text was inspected. Vinson's primary archive first-page text and publisher metadata were available, but a full scanned-PDF fetch did not complete; no later formula from that scan is used. The ring-observability definition was inspected in primary-publisher indexed text. These access distinctions are retained in the source register. They are not a certification that every possible predecessor has been excluded. A specialist contribution review remains appropriate before any submission.

## Reproduction and software contract

Run from the extracted package root. Exact tests use only the Python standard library:

> python code/run_checks.py

This executes the dedicated suite normally and optimized, the 19-method inherited subset once, and the data generator. Actual invocation timestamps, exit codes, code hashes, stdout/stderr hashes and code-before/after agreement are written to `audit/execution.json`. A failed child command stops the harness. Reading a saved PASS string is not the test.

The renderer requires the recorded Matplotlib environment. It uses the generated CSV files without hand-editing their values:

> python code/make_figures.py

The two figures are available as PDF, SVG and PNG. Their final-size labels exceed 9 points. The first visualizes fibre counts, while the second compares the supplied corrupted word with the exact reconstructed record. Both are mathematical constructions; neither is empirical data.

The tested runtime used Python 3.13.5, Matplotlib 3.10.8 and NumPy 2.3.5 on Linux x86_64. XeLaTeX from TeX Live 2025/dev and Biber 2.20 compiled the manuscript. Installed Libertinus fonts are used by the unchanged house style; font binaries are not distributed. The full platform strings appear in `audit/environment.json`. Execution on Joseph's local PC remains a later portability check, not an event inferred from this run.

### What the functions return

`recover_exact` performs Bézout inversion for an injective schedule and substitutes the answer into every supplied reading. For a non-injective schedule it reports ambiguity of the schedule without claiming to decide whether an arbitrary input word is attainable. `decode` instead enumerates the admitted states and counts disagreements at non-erased positions. It returns one candidate only when exactly one fits the supplied error budget; zero or multiple candidates produce distinct exceptions.

The decoder evaluates at most $q^2$ candidates and has a default cap of $10^6$ states. Its modular operation cost is $O(mq^2)$ after forming the rows; exact integer bit complexity is not claimed constant. The cap raises a work-limit exception rather than returning a guessed answer. Prime factorization uses trial division, so the fast coefficient evaluator does not make the entire distance algorithm efficient for arbitrary huge moduli.

A unique fitting candidate is guaranteed to be the true state only under the declared model and damage assumptions. A wrongly identified recurrence, a displaced time label, or excess corruption may yield an incorrect unique candidate. Decoder refusal is a useful control, not a universal model-validity detector.

## Custody and author review

The original Number Ocean manuscript, Pass08 archive, ten-pass plan and design toolkit remain unchanged. Only the selected ancestor Python sources and the two house style files are copied into this focused working package. The provenance map records their source member and digest. The package contains no external article PDFs or font files.

This is a complete author-review manuscript and its supporting material, not a submitted or published paper. The chosen contribution wording avoids first-priority claims. Joseph Shields is the proposed sole author; final content review, contribution approval, funding/competing-interest declarations where applicable, rights decisions and public release approval are pending. AI assistance in source review, mathematical checking, software, drafting and typesetting is disclosed in the parent. No formal proof-assistant certificate or independent external referee report has been obtained for this version.

The updated manuscript board records this draft as delivered and the shape-and-tides manuscript as next. Completing this supplement does not authorize either an external repository write or a Zenodo deposit.


## References

- **koroglu2017** — Mehmet E. Koroglu, Ibrahim Ozbek, Irfan Siap. **Optimal codes from Fibonacci polynomials and secret sharing schemes**. *Arabian Journal of Mathematics*. 6, 297-308. 2017. [DOI](https://doi.org/10.1007/s40065-017-0171-7).
^ref-koroglu2017
- **hermida2021** — José Ángel Hermida-Alonso, Miguel V. Carriegos, Andrés Sáez-Schwedt, Tomás Sánchez-Giralda. **On the regulator problem for linear systems over rings and algebras**. *Open Mathematics*. 19, (1), 101-110. 2021. [DOI](https://doi.org/10.1515/math-2021-0002).
^ref-hermida2021
- **jungers2016** — Raphael M. Jungers, W. P. M. H. Heemels, Atreyee Kundu. **Observability and controllability analysis of linear systems subject to data losses**. 2016. [Source](https://arxiv.org/abs/1609.05840).
^ref-jungers2016
- **vinson1963** — John Vinson. **The relation of the period modulo m to the rank of apparition of m in the Fibonacci sequence**. *The Fibonacci Quarterly*. 1, (2), 37-46. 1963. [DOI](https://doi.org/10.1080/00150517.1963.12431578).
^ref-vinson1963
- **grs2014** — Venkatesan Guruswami, Atri Rudra, Madhu Sudan. **Essential coding theory: The fundamental question**. 2014. [Source](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/chapters/chap1.pdf).
^ref-grs2014
- **shields2026ocean** — Joseph Shields. **Number ocean: A quotient–remainder engine for dynamics, recurrence and recovery**. 2026.
^ref-shields2026ocean
- **shields2026pass** — Joseph Shields. **Arithmetic readouts, damaged records and fixed histories**. 2026.
^ref-shields2026pass
---

**Parent:** [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences]]
