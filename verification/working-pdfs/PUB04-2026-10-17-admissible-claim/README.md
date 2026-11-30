# PUB04 working proposition page check

The tracked working TeX source is `sources/PUB04/source/paper.tex` (version 0.1d, 17 October 2026). `build/paper.pdf` is a **QA-only** rendering. Page 3, saved as `proposition-page.png`, was visually inspected: the revised Proposition 2.1, displayed Green formula and proof fit legibly on the page without clipping.

This PDF is **not** a complete working manuscript PDF. The machine has Tectonic but no Biber. Tectonic's available BibLaTeX bundle expects a different `.bbl` format from the supplied source's `paper.bbl`. A local build-stage Biber no-op and copied `.bbl` with its format header changed allowed page layout inspection, but citations remain unresolved and the bibliography is empty. `tectonic-qa.stdout.log` and `build/paper.log` retain the exact attempt. No supplied PDF or TeX package was modified to work around this. A complete PDF requires a matching Biber/BibLaTeX toolchain, a fresh bibliography build and another visual check.
