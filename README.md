# Generative Relational Geometry — Lean research

Joseph Shields’ GRG v0.15 paper, its formal Lean framework, and the supporting
Continuance research archive. This repository is a private research snapshot.

**Start with the [paper-to-Lean core proof index](docs/GRG%20v0.15%20-%20Definition%20migration.md).**
It links each core result T1–T8 to the exact Lean declaration and records its
hypotheses. The agreed core scope is **8/8 checked**; the explanatory geometry
and expanded atlas are separate.

- [Current GRG paper (PDF)](sources/GRG-v0.15/01_Current/GRG_Condensed_Construction_v0.15.pdf)
- [Editable paper](sources/GRG-v0.15/01_Current/GRG_Condensed_Construction_2026-11-29_v0.15.md)
- [Theorem/source atlas](sources/GRG-v0.15/01_Current/GRG_Theorem_and_Source_Atlas_2026-11-29_v0.15.md)
- [Lean entry point](Continuance.lean) and [GRG modules](Continuance/GRG/)
- [Seven-paper Continuance index](docs/00%20-%20Proof%20Packages.md)
- [Original handover ZIP](archives/GRG_Complete_PC_Handover_v0.15.zip)
- [Full handover sources and history](sources/GRG-v0.15/)
- [Core verification receipt](verification/GRG-v0.15/core-closeout/receipt.json)
- [Snapshot provenance](packaging/snapshot.json)

## Build and check the core

Install Lean using elan, then from this repository:

```sh
lake exe cache get
lake build
lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
```

`lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin the toolchain and
dependencies. The last core milestone passed its integration build and 76
selected transitive axiom checks, covering all 56 new closeout declarations and
all eight core addresses. No new build was run merely to package these unchanged
Lean sources for GitHub. The global audit catalog contains 5,283 declarations;
its earlier full audit and later focused audits have distinct historical scopes.

## Scope and evidence

The core results retain their explicit mathematical hypotheses. Physical
calibration, external analytic estimates and the broader geometry/atlas are
separate; the elementary T8 optimization is not an unconditional RH proof.

The older PUB05 numerical proposal regeneration check remains unresolved.
Its failed reproduction and historical certificates are preserved; a passing
Lean build does not claim that this separate numerical gate passed.

`verification/`, `experiments/` and `project-records/` retain historical and
experimental evidence. Historical absolute paths describe the original machine.
The optional older Python/PDF/Obsidian tools may require those paths to be adapted;
`reading/` includes the related manuscript reading copies. Existing receipts
identify their original workspace inputs. Packaging preserved those inputs,
except for this navigation README (the exact original is preserved under
`packaging/README.workspace-before-packaging.md`). Internal build-artifact
symlinks were made relative. The external cached biber executable is not bundled.

All project-owned Lean source, paper/source history and verification evidence
are included. Reinstallable Lake/Python caches and credentials are excluded.
