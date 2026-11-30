# PUB07 — working PDFs and build evidence

**Current matched files:** [[PUB07 - Working manuscript 2026-10-20-1.4.3.pdf|11-page paper, 1.4.3]] · [[PUB07 - Working supplement 2026-10-20-0.1b.pdf|2-page verification companion, 0.1b]]. The 145-word abstract now states the model, incompatible conditions and limits in a more direct order. TeX and live Obsidian abstract agree. The companion prints the exact parent SHA-256 `cd5a7930fe2c5ab29ba5f360b7739c491bc4e14a0f5c4c53e718164986c5d903`; its own SHA-256 is `dea578d47b6108ec587074cde2e12895d13ae6fd214e8702095b67d2b31780f8`. Tectonic builds PASS (11/2 pages), title, abstract and companion first pages inspected and legible, with no final log errors. Numbered statements unchanged. Current receipt and manifest: `verification/pdf-build/PUB07-working-2026-10-20/`.

**Preserved 17 October pair:** [[PUB07 - Working manuscript 2026-10-17.pdf|working manuscript, 1.4.2]] · [[PUB07 - Working supplement 2026-10-17.pdf|verification companion, 0.1a]].

The supplement prints the exact parent SHA-256 `bd125c8e5a4685217cb29c55af17f663363762347b3be426ca3824b3b909fe47`. Its own PDF SHA-256 is `34104c3b209e771f7a38505936b87a9e34482a44b1ae9c1313a5d8ad7f48ed7a`. The supplied author-review PDF `sources/PUB07/Reciprocal_Radiation_Consistency_v1_4_1.pdf` remains preserved and has a different SHA-256. The working paper source is `sources/PUB07/Reciprocal_Radiation_Consistency_v1_4_1.tex`; its dated 1.4.2 source SHA-256 is `6ad1b5631ddda4123e0a060392bfe6d69d743791849c8436756c79596c5be065`. The new companion source is `sources/PUB07/verification_supplement_working_2026_10_17.tex`. The pre-edit checkpoint is `verification/manuscript-checkpoints/PUB07-2026-10-17-before-working-pdfs/`.

Both numbered results, Proposition 4.1 and Corollary 4.2, are Lean checked under the explicit homogeneous radiation and reciprocal coefficient premises. This does not prove those premises for generic cosmological metrics. The critical and subcritical branch formulas and alternative normalization remain supporting derivations. Independent mathematical and physical review remains open.

The preserved `verification_checks.py` was rerun in an isolated workspace with Python and SymPy 1.14.0: **34/34 specified symbolic groups passed**. The resulting JSON was byte-identical to the preserved source result. An initial system-Python attempt lacked SymPy; the successful rerun used `/home/joe/Work/lola-ds011c3/.venv/bin/python`. The check concerns finite algebraic identities, not observed or simulated universes.

Tectonic 0.17.0 built the parent and companion separately with bundled Libertinus fonts. The parent has 11 pages; the companion has two. Final compiler logs contain no overfull-box, unresolved-reference or missing-glyph diagnostics. All paper pages and both companion pages were inspected in contact sheets. Paper pages 1, 6, 7, 10 and 11 and both companion pages were inspected separately. The visual check establishes legibility, not mathematical correctness. The build commands, exact input/output hashes, symbolic receipt, images and compiler logs are in `verification/pdf-build/PUB07-working-2026-10-17/`.

From the proof-tree root, check the fixed working edition with:

```sh
python3 tools/check_pdf_manifest.py verification/pdf-build/PUB07-working-2026-10-17/WORKING_EDITION_MANIFEST.json
```

[[PUB07 - Proof Package|Result map and readable proofs]] · [[PUB07 - Verification Supplement|Obsidian companion]] · [[PUB07 - Source Notes|Original source notes]]
