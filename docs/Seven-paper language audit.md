# Seven-paper language audit

The current Obsidian reading edition has seven papers, seven verification supplements
and the preserved PUB07 source-notes companion.
The corresponding working TeX edition has six `paper.tex` files, six
`supplement.tex` files and the PUB07 standalone paper. The audit receipt at
`verification/impersonal-language-audit.json` records the hash of each of
these 28 files in the proof tree.

The current lexical check finds **zero personal-prose hits** in those files.
It looks for first- and second-person pronouns and the named possessive
“Joseph's” after masking formulae and fenced code. The PUB02, PUB03 and PUB06
working TeX supplements and the PUB02 and PUB03 Obsidian supplements were
corrected where this check found personal wording. The mathematical statements
and source attributions were left intact. The pre-edit working files are kept
in `verification/manuscript-checkpoints/2026-10-16-impersonal-supplement-prose/`;
the source and reading edit receipts record their before and after hashes.

This is a **lexical gate**, not a complete editorial assessment of clarity,
rigor or rendering. Author metadata, citations and required disclosures remain
properly attributed. Supplied archives and delivered PDFs are preserved as
historical evidence; those delivered PDFs have not been rebuilt from the new
working TeX. The [[PUB02 - Working PDF and build evidence|PUB02 working supplement]]
was separately rebuilt with the corrected sentence and visually checked.
Obsidian's current Markdown text reflects the corrections.

The same gate also scans every top-level Markdown proof-package note in
`docs/` (currently **158**). It reports **zero unquoted personal-prose hits**.
Two exact quotations are disclosed separately: the archived PUB02 phrase in
[[PUB02 - Supporting claims and evidence]] and the named-possessive search
example on this page. They document source history and the audit pattern;
neither is presented as the current scientific voice. A changed quotation or
any additional personal-prose hit fails the gate. The receipt records the
path and SHA-256 of each proof note and the two exceptions.

[[00 - Proof Packages|All seven proof packages]] · [[Proof standard|Evidence labels]]
