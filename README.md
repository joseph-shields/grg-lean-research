# Generative Relational Geometry

**Manuscript, Lean 4 formalization, and supporting mathematical research.**

Generative Relational Geometry studies the relationships preserved by a
transformation and the distinctions needed to reconstruct or continue a
configuration. The construction develops whole-and-difference identities,
sufficient descriptions, golden continuation, equivalent E₈ representations,
retained histories, ordered transport, and arithmetic counting identities.

Research by **Joseph Shields**. Full authorship and editorial credits appear in
the individual manuscripts.

[Read the paper](sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.pdf)
· [Manuscript source](sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.tex)
· [Core theorem index](docs/core-theorems.md)
· [Verification](docs/verification.md)
· [Supporting papers](docs/continuance-papers.md)

## Paper and formalization

The v1.1 manuscript organizes the construction around eight results, T1–T8.
Each has a corresponding checked Lean statement, with its hypotheses recorded
in the [core theorem index](docs/core-theorems.md). The index links directly to
the proof source.

| Part of the construction | Core results |
| --- | --- |
| Whole, distinction, and sufficient description | T1–T2 |
| Golden continuation and E₈ completion | T3–T4 |
| Retained occurrence and ordered comparison | T5–T6 |
| Prime-power counting and square-root balance | T7–T8 |

The formalization establishes these mathematical results under their stated
assumptions. The broader explanatory geometry, physical calibration, and external
analytic estimates have separate status. The [verification guide](docs/verification.md)
describes the exact coverage and remaining research boundaries.

## Build

With elan and Git installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
lake env lean verification/GRG-v1.1/T3FixedPoints.lean
```

The repository pins **Lean 4.34.1** and an exact Mathlib revision. Lake uses
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and
[lake-manifest.json](lake-manifest.json) to select the dependencies.

The historical v0.15 core milestone passed the integration build and **76 selected
transitive axiom checks**, covering all eight core results and all 56 declarations
added in that milestone. Evidence and reproduction instructions are in the
[verification guide](docs/verification.md).

The v1.1 update preserves all eleven tagged equations and the v0.15 atlas.
The changed T3 module and root importer compiled, and **78 selected axiom checks**
plus a unique-positive-fixed-ratio check passed using the existing dependency
cache. See the [v1.1 update record](docs/grg-v1.1.md) for source identities and scope.

## Explore the repository

| Resource | Contents |
| --- | --- |
| [Research guide](docs/README.md) | Reading paths through the paper, proofs, and supporting work |
| [GRG Lean modules](Continuance/GRG/README.md) | Definitions and theorem organization |
| [Supporting papers](docs/continuance-papers.md) | Seven Continuance manuscripts, verification companions, and formal libraries |
| [Source atlas](sources/GRG-v1.1/01_Final_Manuscript/GRG_Theorem_and_Source_Atlas_2026-11-29_v0.15.md) | Detailed source records and expansion routes |
| [Research archive](docs/archive.md) | Earlier editions, original material, computations, and provenance |

## Cite and contribute

For mathematical results, cite the relevant manuscript and edition. For the
formalization, include the repository commit so the proof source is identifiable.
Repository citation metadata is provided in [CITATION.cff](CITATION.cff).

[CONTRIBUTING.md](CONTRIBUTING.md) describes how to propose corrections, check
changed proofs, and preserve the distinction between formal, numerical, and
empirical evidence.
