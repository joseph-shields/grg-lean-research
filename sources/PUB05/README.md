# Two-Spin State Reconstruction from One-Spin Readout
## A four-preparation minimum under isotropic exchange

**Joseph Shields · author-review draft v0.1 · 11 October 2026 · PUB05**

Open `Controlled_Two_Spin_Reconstruction_v0.1.pdf` for the 11-page paper and
`Verification_Supplement_v0.1.pdf` for its seven-page proof, contribution and execution record.
The research is a theoretical inverse problem for a stated effective Hamiltonian and control class.
No experimental observation, external peer review, public deposition or final author approval is claimed.

### Start with the calculation

From this folder, with the dependencies installed:

```sh
python code/demo.py
python code/run_checks.py
python -O code/run_checks.py --out audit/checks_optimized.json
```

The demo starts with two-spin correlations invisible to the first three preparations,
shows the fourth preparation's nonzero local signal, and reconstructs the full state from fifteen means.
The dedicated suite has 32 named methods. Running normally and optimized is two executions,
not 64 independent methods. These commands overwrite generated local run records;
use a working copy to retain the received snapshot.

### Reproduction layers

```sh
python code/replay_inherited.py
python code/generate_data.py
python code/make_figures.py
python code/build_papers.py
python code/check_package.py
```

The inherited replay uses 18 unchanged Pass06 methods in a disposable workspace.
It does not rerun the 216-check atomic source, environmental memory, detuned sector, or orbital sampler.
The figure script reads stored CSVs. The builder needs XeLaTeX, Biber, the usual LaTeX packages,
and installed Libertinus fonts. It copies only generated PDFs and build records back;
font binaries are not included. Style files are byte-preserved from Design System v0.1.
The tested numerical versions are in `requirements.txt`; installation and execution on Joseph's
PC have not been performed here. `code/check_package.py` checks local structure and hashes,
not scientific truth, novelty, security or release permission.

### Scientific boundaries

The input is an arbitrary two-qubit density matrix. The Hamiltonian is known isotropic exchange.
Each experimental copy gets one fixed first-spin pre-rotation, then free evolution,
then a first-spin measurement on a selected axis. No continuous control, joint detector or ancilla
is included in the four-setting bound. Fifteen scalar means require repeated preparations,
not fifteen single shots. The angle optimum uses an explicitly unweighted correlation-contrast
norm and orthogonal axes. The shot allocation is minimax only for the specified raw linear
inverse and squared Frobenius loss. Three extra means test linear consistency, not every possible
model error. All physical preparation and calibration assumptions remain in the paper.

### Files and custody

`source/` holds editable manuscript, supplement and scientific bibliography.
`code/` contains a reusable model, exact symbolic assembly, checks, demo, plot and build scripts.
`data/` contains rational matrices, acquisition settings and calculated figure inputs.
`registry/` maps claims, sources and figures. `audit/` contains actual runs, builds and QA.
`provenance/` preserves the earlier board, source-qualified audit records and selected original
Pass06 files. This private author-review package is not automatically suitable for public export.
Third-party articles are referenced, not redistributed. Code/text/data licensing and final human
declarations remain pending; no open licence is granted by a successful build.

`SHA256SUMS` identifies the received files. Rebuilding creates new local bytes; preserve or regenerate
a manifest only after inspecting those changes. No command in this package uploads or publishes.
