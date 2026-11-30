# Quadrupole Recovery from Orbital Precession
## PUB06 · Author-review paper and evidence package · v0.1

**Joseph Shields · analytical and writing assistance from Astra · 11 October 2026**

Start with `Orbital_Quadrupole_Recovery_v0.1.pdf`, then
`Verification_Supplement_v0.1.pdf`. The editable scientific sources are
`source/paper.tex` and `source/supplement.tex`.

This paper asks what a specified collection of orbital plane turns and apsidal
turns can determine about one fixed, leading-order, exterior mass quadrupole.
It gives the exact plane-turn null space, a two-full-reading inverse and its
sensitivity spectrum, the six-icosahedral-axis inverse, exact missing-orbit
spectra, a matched-reversal nuisance comparison, and covariance/calibration
controls. No actual star/satellite observation or new S301 analysis is included.

## Reproduce

Create an isolated Python environment and install `requirements.txt`. The
pinned versions record the actual run, not a claim that other versions fail.
Then run from this directory:

```sh
python code/check_package.py
python code/demo.py
python code/run_checks.py
python -O code/run_checks.py
python code/replay_inherited.py
python code/generate_data.py
python code/make_figures.py
python code/build_papers.py
```

The first command checks the distributed file manifest and structured evidence
links. It does not prove the mathematics or authorize a release. After reruns,
new logs or PDFs may differ from the distributed manifest; use
`python code/check_package.py --skip-manifest` to check the updated working
records, and retain old logs separately when comparing a new execution.

The scientific suite contains 34 named methods. Normal and optimized execution
are two runs of those same methods. The inherited replay uses 21 selected
unchanged Pass07 methods in a disposable directory. Its overlaps are not
independent discoveries. No network is required after dependencies are installed.

The PDF build requires XeLaTeX, Biber and the fonts referenced by the unchanged
Continuance house style. Font binaries are not bundled. The manuscript uses the
Research profile and the supplement uses Evidence. This package is not a
publisher-native submission. The build runs in a temporary directory and saves
actual logs; the supplement identifies its parent PDF by hash.

## Contents

- `code/`: reusable inverse and design functions, demonstration, tests, figures,
  clean inherited replay and PDF build.
- `data/`: calculated design spectra, all 63 retained subsets and fixed nuisance
  examples. These are theoretical outputs, not measured data.
- `figures/`: PDF, SVG and PNG versions of four calculated figures.
- `source/` and `tex/`: manuscript, supplement, scientific references and
  byte-preserved house styles.
- `registry/`: source, claim, figure and predecessor records, with separate
  mathematical, physical, reproduction and review statuses.
- `audit/`: actual execution records, inputs, failures and repairs, build and
  visual-inspection records, and publication status.
- `provenance/`: original relevant report and selected source, manuscript brief
  and preceding board. Private research locators are custody references, not
  public bibliographic citations.
- `MANIFEST.sha256`: hash of every delivered file except the manifest itself.

## Important scope

The full source tensor has five independent coefficients. All completeness
claims assume the defined separated leading secular channels. The mass/source
frame and normalizations must be supplied. A perfect circle has no measurable
periapsis. The balanced design is E-optimal only for the stated equal normalized
tangent-noise cost. The erasure theorem recomputes an inverse after known whole
orbit records are lost; it does not correct unknown corrupted orbits. Matched
reversal isolates a specified common-rotation nuisance, not every physical
systematic or the unique origin of that nuisance.

Existing orbital multipole inference, spherical designs, fusion frames and
linear statistical design are credited. The exact combined construction is
reviewable; exhaustive priority, external peer review, formal proof-assistant
acceptance, Joseph's final content approval and local-PC portability are not
claimed. S301's earlier negative sensitivity numbers remain attributed context,
not a new calculation in this manuscript.

## Custody and public actions

The textbook, prior manuscripts and original research archives are unchanged.
This is a private author-review package with provenance material; do not copy it
unreviewed into a public repository. Code/text/data rights, notices and public
access need author review. No licence is chosen on the author's behalf. No DOI,
GitHub push, Zenodo deposition or journal submission has been made or authorized
by the creation of this bundle.
