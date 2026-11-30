# GRG Lean release — execution checkpoint v12

30 November 2026. Repository: https://github.com/joseph-shields/grg-lean-research. Reviewed baseline commit `b1fb50ed16446bca3640b06a0d7fc0b367959006`. The user applies and pushes changes themselves. No repository writes or pushes were made by the assistant. Save every subsequent substantive checkpoint to `/GRG_Lean_Release_Checkpoints/`.

## Latest executable package

`grg-update-v11-portable-preflight.zip` is still the latest executable release package. SHA-256: `4ab00f4a94227fc1eea5c74b857c8e2e8c427fcc0c70faab230c4e0bc8a8dc75`. V12 is an execution checkpoint, not a new installer or a new Lean proof. It carries v11 unchanged. Retain the preceding continuation records for the complete preparation history. The earlier v5 archive was unavailable and is not included.

## Actual execution on 30 November

- Container Git 2.47.3. `git ls-remote https://github.com/joseph-shields/grg-lean-research.git HEAD` exited 128: `Could not resolve host: github.com`. Neither `lean` nor `lake` is on PATH; no elan bin directory was found. Full clone, application, build and axiom audit were not run.
- The GitHub connector retrieved `Continuance/GRG/GoldenContinuation.lean` at the reviewed commit. Its text was reconstructed in a temporary local Git repository and independently verified with `git hash-object`; the exact original blob hash was `9cecd9a30ee912b4e74f66a540e9defaa14e683f` (8,453 bytes), matching GitHub. Only this source module was reconstructed; the temporary repository was not a complete checkout.
- `git apply --check` and `git apply` of the exact v11 `grg-v6-t3.patch` both succeeded. Patched module blob: `91f8942fb74d2ad02441a076e474053b0a4c9c0b`. The new declarations occur at lines 204 and 232. The supplemental T3 test has the expected SHA-256 `45bb9717cadb6e365c217bd761a1d95108be9d953a3d9b791d53911c4d9a2f16`.
- `git apply --reverse --check` and `git apply --reverse` succeeded and restored the original GitHub blob hash. This proves patch compatibility and reversibility on the actual source bytes, not Lean typechecking.
- Re-executed all five v11 Python test scripts successfully: release tools, consolidation, verifier hardening, catalog synchronization, preflight. These remain fixture/mock tests, not the full repository run. ZIP integrity test also passed. The package SHA-256 is unchanged.

## Local execution handoff

Extract v11 outside the repository. From the actual local Git repository root (Linux/macOS shell; substitute the real absolute path):

```sh
PKG=/absolute/path/to/grg-v11
git status --short
python3 -B "$PKG/apply_release.py" .
python3 -B "$PKG/apply_release.py" . --apply
python3 -B "$PKG/sync_catalog.py" .
python3 -B "$PKG/sync_catalog.py" . --apply
python3 -B "$PKG/preflight_release.py" . > /tmp/grg-v11-preflight.json
git status --short
git diff --stat
git diff
```

Run commands individually and stop at the first nonzero exit code; review the JSON preflight report. If an older package is already applied, follow v11 README's applicable instructions; do not force an overlapping patch. A v10 or v11 installation needs no reapplication. For earlier v5, reconcile only if the exact archive is recovered. Review new untracked files in addition to the tracked diff. Commit the intended release changes locally only after successful preflight and review; do not push yet. With Lean/elan available and the candidate checkout clean, run:

```sh
lake exe cache get
python3 verification/GRG-v1.0/verify_v1_release.py --output /tmp/grg-v1-verification
```

Choose a new external output directory if it already exists. Return the preflight JSON and verification receipt plus logs (including failures) for reconciliation. Cached dependency binaries are allowed, not independently authenticated. The external original Markdown archive comparison and historical PUB05 numerical reproducibility issue remain separate.

## Remaining release gates

1. Full candidate application, catalog synchronization and read-only preflight on actual checkout.
2. Real Lean integration build, supplemental T3 smoke test, and 78 selected axiom checks. The previous v0.15 receipt remains intact; it is not a fresh result.
3. Reconcile actual failures, if any; update release record and citation/version only after real verification. Then user may commit/tag/push as appropriate.

Do not continue generating new tooling merely because a fresh run is unavailable. Resume on actual local output or a recovered full checkout. The mathematical framework and T1–T8 addresses are preserved; expanded atlas, external estimates, empirical claims and full-catalog kernel verification retain their separate scopes.
