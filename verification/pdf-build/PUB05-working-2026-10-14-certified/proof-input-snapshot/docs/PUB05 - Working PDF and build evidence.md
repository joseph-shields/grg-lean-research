# PUB05 — working PDFs and build evidence

**Working review edition 0.1c, 14 October 2026.** The manuscript and supplement distinguish exact mathematical projection from certified numerical admission. All ten numbered results and all eight currently registered supporting mathematical claims are Lean checked within their declared models and certificate scopes.

## Read the matched edition

- [[PUB05 - Working manuscript 2026-10-14-certified.pdf|Working manuscript — 12 pages]]
- [[PUB05 - Working supplement 2026-10-14-certified.pdf|Matched verification supplement — 8 pages]]
- [[PUB05 - Proof Package|Claim index and readable proofs]]
- [[PUB05 - Supporting claims and evidence|Supporting scope and remaining review]]

## What changed

The 0.1c text states the exact spectral/simplex operation, positive-slack numerical certificate, physical candidate and stored-return distinction, twelve recorded kernel-certified runtime cases, non-Hermitian input target and rejection policy. Ideal statistical confidence remains separate from conditional numerical admission. The measured exact trace-one failure and failed certificate proposal are retained.

A new Lean theorem proves the certified candidate's target Frobenius error is bounded by exact-projection target error plus its certified numerical allowance. All ten numbered mathematical statement bodies are unchanged.

Reader-facing introductory language and the remaining first-person supplement sentence were replaced with neutral exposition. The original execution table is labeled as archived evidence. The unused `float` package dependency was removed; the existing Libertinus/A4 research style was retained.

## Build and verification identity

The supplement prints the actual working parent PDF hash. Source, bibliography, figures, toolchain logs, QA images and the frozen proof receipt at build are recorded in:

`verification/pdf-build/PUB05-working-2026-10-14-certified/WORKING_EDITION_MANIFEST.json`.

Recheck byte identities with:

```bash
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB05-working-2026-10-14-certified/WORKING_EDITION_MANIFEST.json
```

The typesetting workspace is isolated from the source implementation. The original archives and the pre-edit manuscript/Markdown/receipt checkpoint are retained under `verification/manuscript-checkpoints/PUB05-2026-10-14-before-certified-numerics/`. No original PDF or runtime implementation was overwritten.

## Quality checks and remaining work

Both PDFs built with the cached Tectonic/Biber toolchain. Final logs have no overfull boxes, missing characters or undefined references. All twenty pages were inspected in a contact sheet; the four pages containing the new mathematical material were inspected at full detail. The first missing-package build and the earlier generic supplement metadata are preserved in build history.

This verifies the working text, proof correspondence, byte identity and rendering. The supporting inventory is still expanding. Independent review, physical validation and native Obsidian full-page QA remain open. This working edition is not a publication or an unrestricted numerical-backend guarantee.
