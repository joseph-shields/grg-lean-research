<p align="center">
  <img src="docs/assets/grg-banner.svg" alt="Generative Relational Geometry — Joseph Shields. Relationships, transformations, and retained history." width="100%">
</p>

<p align="center">
  <a href="sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.pdf"><strong>Read the paper</strong></a>
  &nbsp; · &nbsp;
  <a href="docs/core-theorems.md"><strong>Explore the proofs</strong></a>
  &nbsp; · &nbsp;
  <a href="docs/README.md"><strong>Research guide</strong></a>
</p>

# Generative Relational Geometry

A mathematical study of relationships, reversible transformations, and the
information needed to recover or continue a configuration.

The construction begins with whole and difference, then develops sufficient
relational descriptions, golden continuation, equivalent E₈ root constructions,
retained histories, ordered transport, and arithmetic counting identities.
This repository brings together the **v1.1 manuscript**, its **Lean 4
formalization**, and the supporting research record.

Research by **Joseph Shields**. Full authorship and editorial credits appear in
the manuscripts.

## The construction at a glance

Eight core results connect the paper to explicit formal statements. The
[theorem index](docs/core-theorems.md) links each result to its Lean declarations
and states the hypotheses.

| Address | Construction | What it establishes |
| :--- | :--- | :--- |
| **T1** | Whole and retained distinction | Whole-and-difference identities and quadratic comparison |
| **T2** | Sufficient relational description | Descriptions that preserve the admitted observations and operations |
| **T3** | Golden continuation | A reversible copy update, fixed ratios, and exact contrast contraction |
| **T4** | Equivalent E₈ completion | Equivalent lattice realizations and exhaustive 240-root carriers |
| **T5** | Retained occurrence | Returned configurations, retained histories, and optimal history encodings |
| **T6** | Ordered comparison | Exponential transport and its order-dependent closed comparison |
| **T7** | Prime-power counting | Exact valuation identities and a controlled rounding bound |
| **T8** | Square-root balance | The optimization identity under the stated nonnegative domain |

## Read, inspect, reproduce

**Read the manuscript.** Start with
[The governing construction · v1.1](sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.pdf).
The [Markdown edition](sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.md),
[authoritative LaTeX](sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.tex),
and [source atlas · v0.15](sources/GRG-v1.1/01_Final_Manuscript/GRG_Theorem_and_Source_Atlas_2026-11-29_v0.15.md)
provide the exposition and source trail.

**Inspect the formalization.** Follow the [core theorem index](docs/core-theorems.md)
into the proofs, or use the [Lean module guide](Continuance/GRG/README.md)
to explore their definitions and connections to the existing framework.

**Understand the evidence.** The v1.1 update compiled the changed T3 module and
root importer; **78 selected transitive axiom checks** and a unique positive
fixed-ratio example passed using the existing dependency cache. The
[verification guide](docs/verification.md) and [v1.1 update record](docs/grg-v1.1.md)
explain the exact scope and provide the receipts.

The core results retain their stated hypotheses. Expanded explanatory geometry,
physical calibration, external analytic estimates, and the unresolved historical
numerical reproduction issue have separate status in the verification guide.

<details>
<summary><strong>Build and check the proofs</strong> — Lean 4.34.1, pinned Mathlib</summary>

With elan and Git installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
lake env lean verification/GRG-v1.1/T3FixedPoints.lean
```

The toolchain and exact dependency revisions are recorded in
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and
[lake-manifest.json](lake-manifest.json). These commands reproduce the normal
build and selected audits; the recorded v1.1 checks reused compiled dependencies.

</details>

## Further reading

| Resource | Where it leads |
| :--- | :--- |
| [Supporting papers](docs/continuance-papers.md) | Seven Continuance manuscripts, verification companions, and formal libraries |
| [Research archive](docs/archive.md) | Original handoffs, earlier editions, computations, and provenance |
| [Contributing](CONTRIBUTING.md) | Corrections, proof changes, and verification expectations |
| [Citation metadata](CITATION.cff) | Repository citation details |

For mathematical results, cite the manuscript and edition. When using the
formalization, include the repository commit to identify the exact proof source.
