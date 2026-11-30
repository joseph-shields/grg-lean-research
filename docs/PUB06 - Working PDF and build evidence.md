# PUB06 — matched working PDFs and build evidence

**Proof-aligned working edition 0.1a:** [[PUB06 - Working manuscript 2026-10-17.pdf|Open the 11-page manuscript]] · [[PUB06 - Working supplement 2026-10-17.pdf|Open the matched 7-page verification supplement]]. The supplement prints the manuscript PDF SHA-256 `c6eba505a1f34712cc52b6b0330e6445a3d43b810229527c4c3330d38c0b9b91`; its own PDF SHA-256 is `3d0e73504c582b46958f642f8656299d4a45a5db52558cfa813b0953dc63d960`.

The working TeX and Obsidian reading paper now state the current formal status: all ten numbered PUB06 results are Lean checked **within their declared leading quadrupole model assumptions**. This does not establish an empirical orbit fit, a complete relativistic model or independent physical review. [[PUB06 - Proof Package|The proof package]] links each result to its readable proof and current formal receipt.

The exact source, bibliography, toolchain, preserved-original and output identities are in `verification/pdf-build/PUB06-working-2026-10-17-proof-aligned/RECEIPT.json`. Tectonic 0.17.0 with Biber 2.17 produced both PDFs with seven resolved bibliography entries each. The logs show no unresolved citations or references, empty bibliography, overfull boxes or missing characters. Contact sheets of all 18 pages and detail views of manuscript page 10 and supplement pages 1 and 7 were reviewed. The printed parent hash and references are legible.

The first supplement build crashed in Tectonic's native-font lookup on the source's hash-printing `\nolinkurl` macro. The original-source and minimal-fontconfig probes reproduced the crash. The working supplement prints the same full hash with `\texttt` and builds successfully; the failed logs and GDB trace remain in the isolated build directory.

The supplied author-review v0.1 PDFs under `sources/PUB06/` remain unchanged. Their original audit manifest remains bound to those delivered PDFs. This working pair has its own identity and receipt. Full-page viewing inside native Obsidian remains open.

[[PUB06 - Proof Package|PUB06 package]] · [[00 - Proof Packages|All packages]]
