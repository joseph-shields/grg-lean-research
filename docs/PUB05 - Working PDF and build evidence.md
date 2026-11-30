# PUB05 — working PDFs and build evidence

**Current matched pair:** working manuscript 0.1c (14 October 2026) and proof-aligned supplement 0.1d (17 October 2026). The pair distinguishes exact mathematical projection from certified numerical admission. At issue, 0.1d described eight registered supporting claims. The live proof registry now has fifteen, including the later opposite-phase contrast, swap-sector energies, opening mixed-state pair, pure complex-phase pair, Hermitian positivity radius and coordinate half-turn rank; all ten numbered and fifteen registered supporting results are Lean checked within their declared models. The [[PUB05 - Unnumbered assertions inventory|source-line inventory]] separates checked printed instances from finite calculations and external premises.

## Read the matched edition

- [[PUB05 - Working manuscript 2026-10-14-certified.pdf|Working manuscript — 12 pages]]
- [[PUB05 - Working supplement 2026-10-17-lean-status.pdf|Current matched verification supplement 0.1d — 8 pages]]
- [[PUB05 - Proof Package|Claim index and readable proofs]]
- [[PUB05 - Supporting claims and evidence|Supporting scope and remaining review]]
- [[PUB05 - Unnumbered assertions inventory|Source-line evidence map]]

## What changed

The 0.1c text states the exact spectral/simplex operation, positive-slack numerical certificate, physical candidate and stored-return distinction, twelve recorded kernel-certified runtime cases, non-Hermitian input target and rejection policy. Ideal statistical confidence remains separate from conditional numerical admission. The measured exact trace-one failure and failed certificate proposal are retained.

A new Lean theorem proves the certified candidate's target Frobenius error is bounded by exact-projection target error plus its certified numerical allowance. All ten numbered mathematical statement bodies are unchanged.

Reader-facing introductory language and the remaining first-person supplement sentence were replaced with neutral exposition. The original execution table is labeled as archived evidence. The unused `float` package dependency was removed; the existing Libertinus/A4 research style was retained.

Supplement 0.1d replaces a stale “no proof-assistant certificate” sentence with the exact current Lean scope. Its parent manuscript, mathematical statements and certified numerical contract are unchanged. The earlier [[PUB05 - Working supplement 2026-10-14-certified.pdf|supplement 0.1c]] remains available as a historical working edition.

## Build and verification identity

The supplement prints the actual working parent PDF hash. Source, bibliography, figures, toolchain logs, QA images and the frozen proof receipt at build are recorded in:

`verification/pdf-build/PUB05-working-2026-10-14-certified/WORKING_EDITION_MANIFEST.json`.

The current supplement 0.1d has its own receipt and manifest under `verification/pdf-build/PUB05-working-supplement-2026-10-17-formal-status/`. It prints the unchanged parent PDF SHA-256 `b30fe0d03c0b6f2efc1ce3ebd83585a05a27453bcb98c8140ef91846a2384df8`; the supplement PDF SHA-256 is `2d01ef4923062d877185ca13c00f62c9b5bc099d800385da3d5f1102caa3bd92`. On 25 October, both PDF hashes and the printed parent digest were rechecked directly and passed. The historical full manifest now fails only on this mutable navigation note, which was edited after issue; its PDF, source, receipt and preserved-original entries still match. The historical manifest is preserved unchanged; see `verification/obsidian-qa/2026-10-25-closeout/pdf-pair-check.json` for current PDF identities.

Recheck the original 14 October parent and supplement 0.1c build manifest with:

```bash
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB05-working-2026-10-14-certified/WORKING_EDITION_MANIFEST.json
```

For the current 0.1d supplement, use the 25 October direct PDF-hash and printed-parent check above. The 17 October manifest remains a historical record and its mutable navigation-note entry no longer matches.

The typesetting workspace is isolated from the source implementation. The original archives and the pre-edit manuscript/Markdown/receipt checkpoint are retained under `verification/manuscript-checkpoints/PUB05-2026-10-14-before-certified-numerics/`. No original PDF or runtime implementation was overwritten.

## Quality checks and remaining work

Both PDFs built with the cached Tectonic/Biber toolchain. Final logs have no overfull boxes, missing characters or undefined references. All twenty pages were inspected in a contact sheet; the four pages containing the new mathematical material were inspected at full detail. The first missing-package build and the earlier generic supplement metadata are preserved in build history.

The separately labelled 0.1d supplement was built with the same toolchain. Its eight pages were inspected as a contact sheet; pages 1, 7 and 8 were inspected in detail, including the formal-status sentence, parent hash and references. Its bibliography resolves eleven cited entries and the final logs have no overfull boxes, missing characters or undefined citations or references. This batch did not rerun the numerical or physical experiments.

This verifies the working text, proof correspondence, byte identity and rendering. Additional unregistered prose may still need review. Independent review and physical validation remain open. Native Obsidian entry-page and PDF opening checks have a separate 25 October receipt; full-page reading remains open. This working edition is not a publication or an unrestricted numerical-backend guarantee.
