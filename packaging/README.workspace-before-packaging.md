# Continuance proof packages

Seven scientific manuscripts, their mathematical proofs, and reproducible checks.

Start with [the paper index](docs/00%20-%20Proof%20Packages.md). Each paper has a
model description, a result list and an explicit account of formal coverage.
The corresponding Obsidian reading copies are in
`/home/joe/Work/Continuance_Papers_Obsidian`.

The [GRG v0.15 definition migration](docs/GRG%20v0.15%20-%20Definition%20migration.md)
connects the enhanced GRG presentation to this same framework. Its T1–T8 map
states the exact checked scope and remaining source connections.

## Reading a result

1. Read its definitions and hypotheses.
2. Follow its written proof in the manuscript.
3. Inspect the named Lean declaration and its verification receipt.
4. Inspect the computational checks, including their input domain and limitations.

Formal proof coverage and computational evidence are recorded separately.
Results awaiting formalisation remain labelled **Pending**.

## Reproducing the formal checks

The Lean version is fixed by `lean-toolchain`. Mathlib and its dependencies are
fixed by `lakefile.toml` and `lake-manifest.json`.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env lean AxiomAudit.lean
python3 tools/verify.py
```

These commands must finish successfully before a verification receipt is accepted.

## Reproducing the scientific checks

The fresh checks used Python 3.14.7. Their installed scientific dependencies
are pinned in `requirements-checks.txt`.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-checks.txt
.venv/bin/python tools/run_scientific_checks.py PUB02
.venv/bin/python -O tools/run_scientific_checks.py PUB02
```

The same runner accepts PUB01 through PUB06. Outputs go into
`verification/computations/`; the supplied historical outputs are preserved.
PUB07 and the independent review controls have separate fresh receipts there.

The historical scientific receipt covers 163 supplied test methods in both execution modes,
34 PUB07 symbolic groups and 20 independent controls. These have the bounded
scopes stated by their check sources and receipts.

## Current coverage

The existing seven-paper registry records 66 numbered and 111 supporting Lean
results under their reviewed hypotheses. The GRG v0.15 core T1–T8 results now
have checked formal counterparts in the same framework; see the linked core
proof index for exact declarations and scope. Explanatory geometry/atlas
expansions and physical/analytic research conditions remain separate.

The older PUB05 numerical proposal reproducibility gate remains open. Its failed
fresh regeneration is distinct from the passing Lean proofs; historical receipts
are preserved alongside the current targeted core evidence.

## Files

| Location | Contents |
| --- | --- |
| `docs/` | Human-readable paper indexes and proof explanations |
| `Continuance/` | Lean definitions and proved results |
| `claim-registry.json` | Statement identities and formal coverage |
| `verification/` | Fresh build, axiom and computation receipts |
| `sources/` | Editable copies of the supplied scientific packages |
| `originals/` | Preserved original Markdown reading files |
| `project-records/` | Source declarations and editorial change records |

The original seven-paper review ZIP and its extracted tree remain reference
editions. Changes to working sources are recorded separately from their archived
execution results. This workspace currently has no Git repository or remote.
