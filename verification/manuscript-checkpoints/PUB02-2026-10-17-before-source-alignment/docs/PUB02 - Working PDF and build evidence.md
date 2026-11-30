# PUB02 — working PDFs and build evidence

**Working manuscript:** [[PUB02 - Working manuscript 2026-10-12.pdf|Open the 14-page paper]].  
**Matched supplement:** [[PUB02 - Working supplement 2026-10-16.pdf|Open the 6-page verification supplement]].  
**Edition:** Private working parent render dated 12 October 2026, with an
impersonal supplement update dated 16 October 2026. The delivered author-review
v0.1 PDFs under `sources/PUB02/` remain preserved.

The paper uses the supplied scientific source with only its working-edition
date and label changed. The supplement names the exact working parent PDF,
uses impersonal wording for the modulo-11 predecessor comparison, states that
the eleven numbered PUB02 results and finite Table 2 are Lean checked, and
distinguishes the delivered build from the working edition. It also states
the open Python decoder refinement and independent-review gates. The 16
October update replaces the personal local-PC wording with “a separate local PC”.

The 12 October working sources and exact patches from the preserved source
remain under `verification/pdf-build/PUB02-working-2026-10-12/`. The current
supplement source and build evidence are under
`verification/pdf-build/PUB02-working-2026-10-16/`.

The unchanged parent paper SHA-256 is
`077df29fc6c2f0653d19a268700669f2ded7bbacb6cd4a7e079a6e058545af88`.
That exact value appears inside the current supplement. Its PDF SHA-256 is
`669ade9c7b2c03fe2c43bb8685bde74f92fed70692c5959154a9d7a8c54c08ce`.
The 16 October `WORKING_EDITION_MANIFEST.json` rehashes five inputs, three
outputs, three receipt/render files and two preserved prior PDFs. Recheck it
from the proof-tree root with:

```sh
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB02-working-2026-10-16/WORKING_EDITION_MANIFEST.json
```

The current supplement was built in an isolated workspace with Tectonic
0.17.0 and Biber 2.17. Its `RECEIPT.json` records the command, input hashes
and scope. The final TeX log has no undefined citations or references,
missing characters or overfull boxes. The manuscript remains 14 pages at
7 × 10 inches; the supplement is 6 A4 pages. Text extraction confirms the
parent hash, corrected formal status and impersonal sentence. The 12 October
editions were inspected in contact sheets; the changed page 5 of the current
supplement was inspected separately. This checks rendering and provenance;
it does not claim whole-paper proof, independent mathematical review or
full-page viewing in Obsidian.

The delivered supplement and 12 October working supplement remain preserved.
Their historical execution and environment records describe their respective
editions. No scientific experiment was rerun for this wording correction.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Open paper-level gates]] · [[PUB02 - Complete period table proof|Finite table proof]]
