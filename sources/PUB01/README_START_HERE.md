# Number Ocean — Independent Paper 1.0

**Joseph Shields · 10 October 2026**

## Read first

`Number_Ocean_Independent_Paper_v1_0.pdf` is the complete 17-page standalone mathematical paper. It contains 11 numbered results (theorems, propositions and a corollary), 33 numbered equations, five vector scientific figures and 15 references. Twelve sources are public original/author references; three are unpublished project inputs, explicitly identified as such.

`Number_Ocean_Verification_Supplement_v1_0.pdf` is the six-page proof/code/source map, finite test scope, citation audit, endpoint record and reproduction guide.

The Markdown text companion preserves the prose, equations, proofs and bibliography. The **LaTeX source is authoritative** for complete typesetting and diagram geometry. It is not a reconstructed text extraction of the PDF.

## Scope and place in the project

The paper derives composition, carries, polynomial state laws, prime-factor onset, cycles and mirrors, word and joint recovery, compatible histories, spectral transfer, series and quadratic carrier recovery. It is self-contained; the connection to Continuance is at the end. The Continuance Reader itself is not modified. The results are presented as a synthesis and explicit derivation, with established methods credited; named catalogue entries are not treated as independent axioms.

## Reproduce the mathematical checks

Use Python with NumPy and SymPy; the release was run with Python 3.13.5, NumPy 2.3.5 and SymPy 1.14.0.

```bash
python -m pip install -r requirements.txt
python code/reproduce.py
```

The runner verifies preserved-input SHA-256 hashes, copies the old suites into a temporary workspace and writes new logs into `audit/reproduction/`. It does not modify the source inputs. All four suites passed: 24 + 15 + 16 + 9 = **64 distinct methods**. The nine publication methods also passed under `python -O`; the repeated run is not added to the total.

For only the new tests and figure/example CSV data:

```bash
python code/test_paper.py
python -O code/test_paper.py
```

## Rebuild the PDFs

Install XeLaTeX, common TeX packages including TikZ/PGFPlots, and the fonts Linux Libertine O, Inter, DejaVu Sans Mono and Latin Modern Math. Font files are not included.

```bash
cd source
xelatex -interaction=nonstopmode -halt-on-error paper.tex
xelatex -interaction=nonstopmode -halt-on-error paper.tex
xelatex -interaction=nonstopmode -halt-on-error supplement.tex
xelatex -interaction=nonstopmode -halt-on-error supplement.tex
```

The build does not require downloaded primary-source PDFs. `references.tex` is the bibliography used in the PDF; reusable entries are also supplied as `bibliography/references.bib` and `references.json`. `SOURCE_AUDIT.md` records what was inspected for each citation, including the limited direct access to the Nerode PDF.

## Source custody

`inputs/` contains selected original Markdown manuscripts, test code and CSV fixtures, not whole previous release archives. Both the 22-law and 27-law v0.4 branches are preserved with distinct names/paths. The 22-law snapshot is recovered from the v0.5 archive's `source_complete_zip` directory; this is important because later attachments reuse earlier basenames.

`audit/INPUT_MANIFEST.json` records the original archive, member, size and SHA-256 for each preserved input. Fresh execution logs, data and environment records live separately. `RELEASE_MANIFEST.json` hashes the delivered payload (excluding itself). Neither external journal papers nor font files are redistributed.

This version is an author-review manuscript. Astra assisted with analysis, drafting, code and typesetting. The execution log records computation, not journal acceptance or external peer review.
