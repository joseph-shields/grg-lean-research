# PUB02 — working PDFs and build evidence

**Current matched edition 0.1b (20 October 2026):** [[PUB02 - Working manuscript 2026-10-20-0.1b.pdf|14-page paper]] · [[PUB02 - Working supplement 2026-10-20-0.1b.pdf|6-page supplement]]. The abstract now states the exact residue model, counted fibres, sharp sample/damage result and excluded analogue or unknown-time cases in shorter sentences. The live [[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences|Obsidian paper]] and [[PUB02 - Verification Supplement|Obsidian supplement]] use the same edition and parent hash. No numbered mathematical statement changed. The parent SHA-256 is `c566a9801b0f9b4f0f903359694791dd59acbfa32a03cfb487275d0dd359bc42`; the supplement prints it and has SHA-256 `fa9b9cea7d72697f5288dc5e8ca1108521ec35211e6f230864bde4c3f9008cdb`.

The isolated build, source hashes and page QA are at `verification/pdf-build/PUB02-working-2026-10-20-0.1b/`. The previous TeX, Markdown and PDF note are checkpointed at `verification/manuscript-checkpoints/PUB02-2026-10-20-before-abstract/`. Recheck the current edition with `python3 tools/check_pdf_manifest.py verification/pdf-build/PUB02-working-2026-10-20-0.1b/WORKING_EDITION_MANIFEST.json`. Independent review and unrestricted Python decoder refinement remain open. No scientific tests were rerun for this editorial build.

## Prior working paper and supplements


**Working manuscript:** [[PUB02 - Working manuscript 2026-10-12.pdf|Open the 14-page paper]].  
**Matched supplement:** [[PUB02 - Working supplement 2026-10-17-source-aligned.pdf|Open the prior 6-page verification supplement]].  
**Prior supplement:** [[PUB02 - Working supplement 2026-10-16.pdf|Open the preserved 16 October edition]].  
**Edition:** Private working parent render dated 12 October 2026, with an
impersonal tracked supplement update 0.1a dated 17 October 2026. The delivered author-review
v0.1 PDFs under `sources/PUB02/` remain preserved.

The paper uses the supplied scientific source with only its working-edition
date and label changed. The supplement names the exact working parent PDF,
uses impersonal wording for the modulo-11 predecessor comparison, states that
the eleven numbered PUB02 results and finite Table 2 are Lean checked, and
distinguishes the delivered build from the working edition. It also states
the open Python decoder refinement and independent-review gates. The 16 October update replaced the personal local-PC wording with “a separate local PC”. The 17 October source alignment promotes that staged text into the tracked TeX and live Obsidian note, with the exact working parent identity and current formal status. No numbered result body changed.

The 12 October working sources and exact patches from the preserved source
remain under `verification/pdf-build/PUB02-working-2026-10-12/`. The 16 October supplement and build evidence remain under
`verification/pdf-build/PUB02-working-2026-10-16/`. The current 17 October source-aligned build and receipt are under
`verification/pdf-build/PUB02-working-supplement-2026-10-17-source-aligned/`. The pre-edit tracked TeX and Markdown are in
`verification/manuscript-checkpoints/PUB02-2026-10-17-before-source-alignment/`.

The unchanged parent paper SHA-256 is
`077df29fc6c2f0653d19a268700669f2ded7bbacb6cd4a7e079a6e058545af88`.
That exact value appears inside the current supplement. The 17 October PDF SHA-256 is
`7d0cc3e93b5dd2d9bd79d0d8f183439e952f04cac1295f952517fdd0ce24eec3`. The 16 October PDF remains `669ade9c7b2c03fe2c43bb8685bde74f92fed70692c5959154a9d7a8c54c08ce`.
The current `WORKING_EDITION_MANIFEST.json` binds the tracked sources, matched PDFs, receipt and visual QA. Recheck both dated manifests from the proof-tree root with:

```sh
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB02-working-supplement-2026-10-17-source-aligned/WORKING_EDITION_MANIFEST.json
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB02-working-2026-10-16/WORKING_EDITION_MANIFEST.json
```

The 17 October supplement was built in an isolated workspace with Tectonic
0.17.0 and Biber 2.17. Its `RECEIPT.json` records the command, input hashes
and scope. The final TeX log has no undefined citations or references,
missing characters or overfull boxes. The manuscript remains 14 pages at
7 × 10 inches; the supplement is 6 A4 pages. Text extraction confirms the
parent hash, corrected formal status and impersonal sentence. The 17 October supplement was inspected in a six-page contact sheet; pages 1, 5 and 6 were inspected separately. Earlier 12 and 16 October visual checks remain historical. This checks rendering and provenance;
it does not claim whole-paper proof, independent mathematical review or
full-page viewing in Obsidian.

The delivered supplement and 12 October working supplement remain preserved.
Their historical execution and environment records describe their respective
editions. No scientific experiment was rerun for this wording correction.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Open paper-level gates]] · [[PUB02 - Complete period table proof|Finite table proof]]
