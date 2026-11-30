# PUB02 — working PDFs and build evidence

**Working manuscript:** [[PUB02 - Working manuscript 2026-10-12.pdf|Open the 14-page paper]].  
**Matched supplement:** [[PUB02 - Working supplement 2026-10-12.pdf|Open the 6-page verification supplement]].  
**Edition:** Private working render dated 12 October 2026. The delivered
author-review v0.1 PDFs under `sources/PUB02/` remain preserved.

The paper uses the supplied scientific source with only its working-edition
date and label changed. The supplement now names the exact new parent PDF,
uses impersonal wording for the modulo-11 predecessor comparison, states that
the eleven numbered PUB02 results and finite Table 2 are Lean checked, and
distinguishes the preserved delivered build from this new render. It also
states the open Python decoder refinement and independent-review gates.
The working sources and exact patches from the preserved source are under
`verification/pdf-build/PUB02-working-2026-10-12/`.

The parent paper SHA-256 is
`077df29fc6c2f0653d19a268700669f2ded7bbacb6cd4a7e079a6e058545af88`.
That exact value appears inside the matched supplement. The supplement PDF
SHA-256 is
`b92e634b99254d890153d2e0b3764baddaebe8184c178af2810312508d0986ab`.
The `WORKING_EDITION_MANIFEST.json` in the build directory rehashes eight
working inputs, two outputs, four receipt/patch files and five preserved
originals. Recheck it from the proof-tree root with:

```sh
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB02-working-2026-10-12/WORKING_EDITION_MANIFEST.json
```

Both PDFs were built in an isolated workspace with Tectonic 0.17.0 and Biber
2.17; the exact commands and binary identity are in `RECEIPT.json`. The final
TeX logs have no undefined citations/references, missing characters or
overfull boxes. The manuscript is 14 pages at 7 × 10 inches; the supplement
is 6 A4 pages. Text extraction confirms the parent hash and corrected formal
status. Every page was inspected in contact sheets, with the updated dense
supplement page inspected separately. This checks rendering and provenance;
it does not claim whole-paper proof, independent mathematical review or
full-page viewing in Obsidian.

The original supplement still names and hashes the original delivered PDF.
Its historical execution and environment records describe that earlier
edition. The separate working supplement names this edition and identifies
the historical records as such.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Open paper-level gates]] · [[PUB02 - Complete period table proof|Finite table proof]]
