# Generative Relational Geometry — PC handover
Snapshot: 29 November 2026 · current paper v0.15 · originating research Joseph Shields.

## Start here
Open GRG_Condensed_Construction_v0.15.pdf for the current exposition. The matching .tex and .md are editable source; the v0.15 atlas is the detailed theorem/source index. Keep the stable T1–T8 addresses when reworking the Lean project. The recovery ledger contains the 638 original record IDs; the integrated dependency map gives 41 modules and 81 typed dependencies. Keep the exact v0.28 and v0.30 audit snapshots because the atlas references those versions by section; use v0.39 for the cumulative audit. The proof obligation register records precise outstanding interfaces and is an earlier checkpoint, not a fresh status audit.

## Suggested Lean work order (navigation, not a verified Lean dependency graph)
| Address | Suggested formalization | Atlas modules |
|---|---|---|
| T1 | Square identity, sum/difference inverse, polarization and reflection | SQ SC MIX |
| T2 | Observation profiles, equivalence, congruence and factorization | C R T INV QUOT MEM CLOS |
| T3 | Golden ratio, copy update, projective contraction and polar decomposition | GOLD |
| T4 | Binary code, finite reflection orbit, lattice isometry and E8 | SIGN CODE E8 E8ALT TURN |
| T5 | Path words, endpoint fibres, occurrence grade and history lift | PATH GRADE WEIGHT TIME |
| T6 | Jacobians, metric and transport, curvature and response | OBS TIDAL GRAV ROUTE VAC COSPH SPIN CHANNEL GAUGE FLUID AFFINE |
| T7 | Prime-power valuation, finite products, carry and recurrence | DIV REC RECOVER COLL COLLOPEN |
| T8 | Divisibility and square-root balance; separately track analytical inputs | REF ZETA POLY MATCH RHOPEN |

Use the atlas's refined theorem proof index for precise hypotheses and source locations before translating each statement. The archive contains existing research documents and Python verification/build scripts, not a compiled Lean project or a Lean proof of the eight sections. It does not alter your existing Lean repository. Preserve model assumptions and separately track physical and analytical obligations in Lean rather than installing them as unmarked axioms.

## Archive layout
01_Current: current paper and core references (flat filenames for relative Markdown links).
02_Sources_and_Checks: selected underlying research and original Python scripts.
03_Version_History: earlier versions and pass notes. These are historical snapshots, not competing current definitions.

The Python scripts are copied unchanged. Some require sympy, networkx, numpy or other dependencies, refer to the original /mnt/data and files/ layout, or WRITE manuscript/audit outputs. Inspect and adapt paths in a scratch copy before running; no scripts were executed as part of this export. The original primary library is broader than this selection; the source ledger indexes further files not included. The user's existing home-PC Lean work is not included. Each archive has a SHA-256 manifest of its source payload.
