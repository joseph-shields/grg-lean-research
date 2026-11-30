# Tidal Reconstruction from Distance Histories
## A conserved relative-motion record completes the inverse

**Joseph Shields · PUB03 · Author-review version 0.1 · 11 October 2026**

Open `Tidal_Reconstruction_v0.1.pdf` for the paper and
`Verification_Supplement_v0.1.pdf` for the proof/source/execution map.
The manuscript and supplement are editable in `source/`. The paper uses the
unchanged Folio house style; the supplement uses Evidence.

### What this package establishes

Within the nonsingular infinitesimal Jacobi model, a twice continuously
differentiable positive-definite Gram history and a constant skew relative-motion
record determine all compatible motions, up to fixed orthogonal spatial axes.
The material tidal form gives the instantaneous tidal spectrum directly.
Distance-only data give a sharp minimum tidal trace, not an ordering of all
individual eigenvalues. A simultaneous-data bound covers uncertainty in the Gram
matrix, both derivatives and the skew record. Explicit examples distinguish
physical tides, rotating-camera artifacts, ruler drift, caustics and finite
sampling.

The complete proofs establish the mathematical families. Numerical checks are
implementation evidence, not empirical confirmation or proof-assistant acceptance.
The three-dimensional physical application assumes a common proper-time clock,
parallel frame, labelled infinitesimal connecting vectors and free fall. Finite
radar data do not automatically supply the Gram history assumed by the theorem.

### Contents

- `source/paper.tex`, `source/supplement.tex`, `source/references.bib`: scientific sources.
- `code/tidal.py`: reusable matrix reconstruction and error-bound functions.
- `code/test_tidal.py`: 30 dedicated verification methods.
- `code/replay_inherited.py`: 14 selected unchanged Pass05 methods, run in a disposable copy.
- `data/`, `figures/`: generated model data and three reproducible figures.
- `provenance/`: exact source identities, predecessor comparison, claim map and unchanged ancestor files.
- `audit/`: actual execution evidence, environment, parent PDF identity and final visual/structural checks.
- `MANUSCRIPT_BOARD.md`: updated programme manuscript status.

### Reproduce in a working copy

Preserve this delivered folder or ZIP before running commands: a fresh run replaces
local generated data and audit outputs. The manifest identifies the delivered bytes,
not every subsequently regenerated PDF. PDF timestamps can change byte digests.

After installing the declared dependencies in an approved environment, execute from
the package root:

```sh
python code/run_checks.py
python code/make_figures.py
python code/build_papers.py
```

`run_checks.py` runs the 30-method suite normally and under `python -O`, then the
14 inherited methods and the data generator. Repeated modes are not additional
methods, and inherited overlap is not independent scientific evidence. The runner
captures actual process times, exit codes, commands, source hashes and console logs.
It performs no network installation. `make_figures.py --show` also displays figures.

The mathematical checks need NumPy, SciPy and SymPy. Figures need Matplotlib.
`requirements.txt` records the versions used here with Python 3.13.5 on Linux;
Joseph's local-PC reproduction remains pending. The PDF build additionally needs
XeLaTeX, Biber and the LaTeX packages named by `tex/continuancepaper.sty`, including
Libertinus. No font binaries are included. Install TeX dependencies through the
local TeX distribution rather than copying font files into the research archive.

For a small matrix calculation:

```python
import sys
sys.path.insert(0, "code")
import numpy as np
from tidal import spectrum
G = np.eye(3)
H = 0.4 * np.eye(3)
K = 0.08 * np.eye(3)
W = np.array([[0., -1., 0.], [1., 0., 0.], [0., 0., 0.]])
print(spectrum(G, H, K, W))  # [0.0, 0.25, 0.25], up to floating point
```

This is the same-shape example at time zero with alpha=0.2, omega=0.5.

### Review and publication

This is a private working/author-review package, not an approved public deposition.
The exact inverse is stated over its defined data class; historical novelty is not
asserted. A bounded primary-source comparison is documented, with specialist review
still pending. Joseph's final content approval, public evidence/rights/licensing,
author declarations, local-PC reproduction and any submission remain separate gates.
No DOI, repository push, journal submission or Zenodo record has been created.

Astra assisted with source inspection, mathematical development and checks, software,
drafting and typesetting. Proposed human author responsibility remains with Joseph
Shields, subject to his review. The existing textbook, Number Ocean v1.0, PUB02 and
all previous pass archives were preserved.
