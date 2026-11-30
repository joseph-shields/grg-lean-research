# Scheduled Scalar Recovery and Error Correction for Modular Recurrences

**Joseph Shields · Author-review manuscript v0.1 · 11 October 2026**  
Programme identity: **PUB02**. No public release, DOI or journal submission has been made.

## Start here

Read `Scheduled_Scalar_Recovery_v0.1.pdf` for the complete 14-page paper. Read `Verification_Supplement_v0.1.pdf` for the six-page proof, computation and source map. The editable scientific sources are `source/paper.tex`, `source/supplement.tex` and `source/references.bib`. The paper uses the unmodified Folio house style; its supplement uses Evidence.

The paper concerns exact scalar residues of a two-coordinate modular recurrence at **known acquisition indices**. It proves fibre counts, a sensor criterion, exact record separation, fixed-sensor sampling optimality, and sharp substitution/erasure bounds. It does not claim correction of arbitrary decimal digits, unknown timestamps or analogue noise. Classical Fibonacci codes are credited; the closest 2017 predecessor is compared explicitly.

## Reproduce the mathematics

From this extracted directory, with Python 3.10+ syntax support (execution actually tested on 3.13.5):

```sh
python code/run_checks.py
```

This runs **26 dedicated methods normally and optimized**, **19 selected unchanged ancestor methods once**, and regenerates the exact CSV/JSON demonstration data. No network access or nonstandard package is required for the mathematical checks. The 19 inherited methods overlap the dedicated checks; the counts are not independent-discovery counts. No Collatz or large external scans run.

For individual jobs:

```sh
python code/test_recovery.py --report audit/tests_normal.json
python -O code/test_recovery.py --report audit/tests_optimized.json
python code/replay_inherited.py
python code/generate_data.py
```

The harness replaces generated local execution logs and data. Preserve the supplied archive or work on an extracted copy when comparing original versus fresh runs. It does not mutate the protected source archives on your PC.

## Rebuild figures and PDFs

After explicitly installing the optional versions in `requirements-figures.txt` in your chosen environment:

```sh
python code/make_figures.py
python code/build_papers.py
```

The PDF builder additionally needs XeLaTeX, Biber, the LaTeX packages used by the two supplied style files, and installed Libertinus fonts. No font binaries are bundled. See `audit/environment.json` for the tested versions. The builder uses a temporary compilation directory, refreshes the parent PDF identity and rebuilds the supplement. It refuses overfull boxes, missing glyphs and unresolved references. It does not independently validate mathematical proofs, grant human approval or publish anything.

## Use the reference inverse

```python
import sys
sys.path.insert(0, "code")
from recovery import recover_exact, decode, state_distance

assert recover_exact((0, 3, 8), (7, 29, 22), 30) == (7, 11)
received = (7, 11, 1, 29, 17, 16, 10, 19, 22)
assert decode(tuple(range(9)), received, 30, errors=2) == (7, 11)
assert state_distance(tuple(range(9)), 30) == 6
```

`None` marks an erasure. The transparent decoder enumerates at most the declared state budget (one million by default). It rejects zero candidates, several candidates and over-budget work separately. A unique answer is guaranteed correct only when the actual model and error budget are correct.

## Evidence and review

`audit/execution.json` records actual commands, timestamps and code hashes. `audit/tests_*.json` records exact ranges and counts. `provenance/CLAIM_MAP.json` maps all eleven numbered results to their proofs and the retained Pass08 identities. `provenance/SOURCE_REGISTER.json` states which external sources were inspected fully or only at a specified location. `CONTRIBUTION_AND_REVIEW.md` explains the predecessor overlap and review boundary.

`MANIFEST_SHA256.csv` binds this delivered working package. Rebuilding logs, PDFs or data intentionally changes their digests; preserve the old manifest to compare versions. Author approval and public licensing remain pending. The private provenance records in this working bundle require review before any public export. No external article PDFs, unrelated research archive or font files are included.

The existing Number Ocean paper, prior pass archives, design toolkit and textbook are unchanged. The next proposed manuscript is the shape-and-tides inverse, as shown in `MANUSCRIPT_BOARD.md`.
