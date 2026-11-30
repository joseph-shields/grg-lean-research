# Positive Source-Pair Preparations for Separating Screened Field Responses

**Joseph Shields · PUB04 · author-review version 0.1 · 11 October 2026**

The paper studies how nonnegative joint source preparations with unchanged individual marginals can isolate a screened spectral sector. The main new manuscript-level result is a sharp contrast limit and explicit optimal preparations. The field equation remains fixed. This is a theoretical model and inference protocol, not a demonstrated laboratory apparatus or an E8 Lie gauge theory.

## Read

- `Source_Pair_Filtering_v0.1.pdf` — 13-page main manuscript, eleven numbered mathematical results.
- `Verification_Supplement_v0.1.pdf` — seven-page evidence, contribution and reproduction supplement.
- `source/paper.tex`, `source/supplement.tex`, `source/references.bib` — editable scientific content.
- `review/LITERATURE_REVIEW.md` — bounded predecessor comparison, access limitations and remaining specialist review.
- `review/claims.json` — stable claim IDs, assumptions, provenance, proof and test links.

The text refers to whole spectral sectors: isolating an eigenspace does not recover its degenerate basis components. Forty-fold contrast in the level-58 example is not a forty-fold precision prediction.

## Reproduce

The recorded interpreter is Python 3.13.5. NumPy, SciPy, SymPy and Matplotlib are pinned in `requirements.txt`. Installing them is a separate local setup action. No code here installs packages, contacts the network or publishes anything. Inspect inherited source code before executing it. The fast checks can be run offline once dependencies are available.

```sh
python code/check_package.py
python code/run_checks.py
python -O code/run_checks.py --record dedicated_optimized.json
python code/replay_inherited.py
python code/generate_data.py
python code/make_figures.py
python code/demo.py --level 58
python code/build_papers.py
```

The first command checks the frozen download. Run the remaining regeneration commands in a working copy. They intentionally create new logs and PDF bytes, so the original manifest and figure-output fingerprints no longer describe that regenerated copy. Keep its new outputs separately for comparison and review rather than rewriting the original custody record.

On a system using many BLAS threads, setting `OPENBLAS_NUM_THREADS=1` and `OMP_NUM_THREADS=1` avoids overhead for these small matrices. Normal and optimized runs each execute the same 32 dedicated methods; the selected inherited replay executes 21 unchanged methods, separately counted. The old 125/78/100 ancestral suites are not rerun by these commands.

`demo.py` prints exact class weights, the maximal contrast and a finite-source two-distance recovery. Optional `--json PATH` writes a new output only; it refuses to replace an existing file.

The main entry points write generated data, logs and PDFs within this package. For a new reproduction, first make a working copy or preserve its existing logs. The original source snapshots under `provenance/` are not edited by the commands. PDF builds require XeLaTeX, Biber and the fonts specified by the unchanged house style. Font binaries are not included. A rebuilt PDF need not have the same hash across environments; compare the scientific outputs and record the new artifact hashes.

## Scope and finite controls

`filtering.py` reconstructs the integer graph and scaled projectors. Class and probability identities use integer or rational arithmetic. Finite-source propagation and sampling-noise checks use double precision, with their assumptions and tolerances recorded. The floating-point spatial implementation uses uniform balls; the paper proves the exterior factorization for general fixed compact spherical densities. Its kinetic-extension helper admits nonnegative eta and zeta, a subset of the broader positive-eigenvalue family discussed in the theorem.

Numerically unresolvable, nonpositive or overlapping inputs are rejected. The small-argument ball factor uses a stable analytic series; very large floating-point amplitudes lie outside this reference implementation. `source_parameters` allows a relative roundoff-scale negative intercept of at most 1e-12 times max(1, |slope|) and clips that to eta=0; this is a numerical boundary convention, not a new fitted parameter.

The complete error budget for an actual device is not supplied. Source control, class calibration, fixed source shape/depth, common readout normalization, timing, instrument noise and correlations would have to be measured. The paper supplies explicit consequences and controls for those requirements.

## Evidence custody

The supplement identifies its exact parent PDF hash. `audit/` contains actual run times, code hashes, outputs and build logs. `provenance/immutable_sources.json` records the preserved sources; the initial mistyped determinant fixture and its correction remain visible under `audit/`. No failed development event was converted into a successful historical run.

`SHA256SUMS` covers all delivered package files except itself. `code/check_package.py` checks the manifest when present, the parent identity, source immutability and the recorded semantic links. It is a metadata/integrity checker, not a mathematical proof assistant or a release-authorization system.

## Publication status and rights

This is a private author-review working bundle. No journal, repository release, DOI or archival deposit is claimed. Final author review, external contribution review, local-PC portability and rights/licensing decisions remain pending. No licence for public redistribution is selected here. The public predecessors are referenced, not redistributed as full papers. The existing textbook and preceding papers remain unchanged.
