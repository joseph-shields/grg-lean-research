# PUB01 — working PDFs and build evidence

**Current matched edition 1.0c (19 October 2026):** [[PUB01 - Working manuscript 2026-10-19 1.0c.pdf|19-page paper]] · [[PUB01 - Working supplement 2026-10-19 1.0c.pdf|7-page supplement]]. The abstract now states the question, main results and finite-model boundary in shorter sentences. The live [[PUB01 - Number Ocean|Obsidian paper]] and [[PUB01 - Verification Supplement|Obsidian supplement]] use the same edition and parent identity. The source-era computation label introduced in 1.0b remains explicit. No numbered mathematical statement changed; the 64 archived methods were not rerun for this editorial PDF build.

The parent PDF SHA-256 is `034411f0e0a53f79e922888397fa5b04def8cb71013083a4c076562b7f1c7d21`; the supplement prints that hash and has SHA-256 `73c0efabc2d29d1520ccab24e8dae47209ba23dfb5e14b1b4b26b2fbbbe24df0`. Isolated source, build logs, page render and receipt are in `verification/pdf-build/PUB01-working-2026-10-19-1.0c/`. The pre-edit TeX and Markdown checkpoint is `verification/manuscript-checkpoints/PUB01-2026-10-19-before-abstract-reading-alignment/`. Recheck this edition with `python3 tools/check_pdf_manifest.py verification/pdf-build/PUB01-working-2026-10-19-1.0c/WORKING_EDITION_MANIFEST.json`.

## Prior matched edition 1.0b (19 October 2026)

**Prior matched edition:** [[PUB01 - Working manuscript 2026-10-19.pdf|19-page paper]] · [[PUB01 - Working supplement 2026-10-19.pdf|7-page supplement]]. The paper labels the 64-method record and Fourier residual as **archived delivered-source execution** and explicitly says this PDF build did not rerun those methods. The supplement prints that edition's parent PDF SHA-256, `314a7a6b398e8184515e98f1bedefad7985cbb78c5f5720e19f45840583c666e`; its own SHA-256 is `1178a758755a3e6f2227eac56d7dc24fb337747cc8b577c84906949ef6dddaa8`. Numbered mathematical statements did not change. The manuscript footer, supplement edition and PDF links agree. The source checkpoint, isolated Tectonic build and hashes are at `verification/pdf-build/PUB01-working-2026-10-19/` and `verification/manuscript-checkpoints/PUB01-2026-10-19-before-source-era-label/`.

The 1.0b manifest is historical. It refers to then-current working source and this build note, which have since changed; the 1.0b PDFs themselves remain byte-for-byte preserved.

The prior 17 October 1.0a paper and supplement are preserved below. During this 19 October batch, an accidental command in the 17 October workspace rewrote its `paper-build-output.log`. The 17 October paper PDF was restored byte-for-byte from its unchanged `docs/` copy; its prior manifest still records the original log hash. Among the preserved 17 October build artifacts, **that log is the sole hash mismatch**. The same old manifest also references working source and this build note, which changed deliberately for later editions. The 1.0b receipt records the replacement log hash. No earlier build result is relabelled as a current test.

## Prior matched edition 1.0a (17 October 2026)

**Working manuscript:** [[PUB01 - Working manuscript 2026-10-17.pdf|Open the 19-page paper, edition 1.0a]].  
**Matched supplement:** [[PUB01 - Working supplement 2026-10-17.pdf|Open the 7-page verification supplement, edition 1.0a]].  
**Original author-review PDFs:** `sources/PUB01/Number_Ocean_Independent_Paper_v1_0.pdf` and `sources/PUB01/Number_Ocean_Verification_Supplement_v1_0.pdf` remain preserved.

The 1.0a working paper and supplement state that all eleven numbered PUB01 results are Lean checked within their declared finite-state and algebraic models. The supplement prints the exact working parent PDF SHA-256, `45e7f3c40533127ce9703101442f35384a3dc56a57bc3581df203cb706e246a8`, and identifies the source proof package. Its PDF SHA-256 is `cf8b33956b88e9e729c2dbee2985906a6b8d67a401fdd9a6cc7060b6a1c51bfb`. The stronger intermediate equality of individual singular values with Fourier multiplier magnitudes is not separately formalized; the numbered spectral operator and singular-value bounds are checked. Independent mathematical review remains open.

The 1.0a tracked working `paper.tex`, `supplement.tex` and `preamble.tex` were buildable with Tectonic 0.17.0 using bundled Libertinus Serif, Sans, Mono and Math fonts. The delivered v1.0 source used Linux Libertine O, Inter, DejaVu Sans Mono and Latin Modern Math; the source and font change is confined to this dated working edition. The initial isolated feasibility build failed on unavailable font names, then on uncached `colortbl.sty`, `multirow.sty` and `pgfplots.sty`; the build log retains that sequence. The unused table-color and multirow dependencies were removed from the working preamble, and Tectonic fetched PGFPlots into its local bundle. The final PDFs build offline with the recorded input data. The original version 1.0 release manifest remains historical and is not relabelled as a current working-edition manifest.

The 64 distinct test methods are **archived source-edition execution**, not a new run for these PDF changes. The working supplement labels them accordingly. The final Tectonic logs have no undefined citations/references, missing characters or overfull boxes. All 19 paper pages and seven supplement pages were inspected in contact sheets; paper pages 1, 17 and 19 and supplement pages 1 and 7 were inspected separately. Rendering and source identity are distinct from Lean proof and independent review.

The exact source/build hashes, pre-edit checkpoint, toolchain, final PDFs and QA images are in `verification/pdf-build/PUB01-working-2026-10-17/` and `verification/manuscript-checkpoints/PUB01-2026-10-17-before-working-pdfs/`. Recheck the working edition from the proof-tree root:

```sh
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB01-working-2026-10-17/WORKING_EDITION_MANIFEST.json
```

[[PUB01 - Proof Package|PUB01 proof package]]
