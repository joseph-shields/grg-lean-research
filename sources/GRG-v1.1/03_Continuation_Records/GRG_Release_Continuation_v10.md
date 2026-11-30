# GRG Lean release — continuation checkpoint v10

30 November 2026. Repository: https://github.com/joseph-shields/grg-lean-research. Reviewed commit: `b1fb50ed16446bca3640b06a0d7fc0b367959006`. User applies updates locally and pushes themselves; no repository writes were made by the assistant. Save each new package and cumulative checkpoint to `/GRG_Lean_Release_Checkpoints/` in the Library, retaining older versions.

## Recovery instructions

Start with the latest versioned package in that folder, currently `grg-update-v10-catalog-compatibility.zip` (SHA-256 `74dc1e9098c417c8b188dca95d8b8d75b456f258106eee98a49081bd4e163f9e`). It supersedes v6–v9, not the unavailable earlier 46-file v5 package. Materialize the exact archive if needed. The v9 installer and verification runner are unchanged, followed by the new `sync_catalog.py` dry run and apply. Check the current GitHub baseline before further changes. No fresh Lean receipt exists.

## Completed

- v6: two explicit T3 algebraic/positive fixed-point declarations and unique-existence smoke test prepared as a patch; no fresh Lean run.
- v7: exact v1.0 PDF, Markdown, TeX, editorial record; all eleven tagged displays T1–T8 and S1–S3 unchanged from v0.15. Preserve v0.15 source and atlas, copy atlas for v1.0 links, refresh navigation and declaration anchors. Separate fresh release runner.
- v8: combined installer, staged delta and conflict rejection; fresh and v6-installed synthetic fixtures tested.
- v9: historical Git blob pins for configuration and evidence; independent manuscript hashes; pinned T3 smoke-test bytes; verify all nine Git dependency revisions and clean source checkouts; record Lean/Lake versions, exact axiom results and log hashes; fail on missing, extra or duplicate results, nonallowlisted axioms, failed build, changed inputs; write failure receipt after output directory creation. Guarded two-file upgrade for existing v8 installations. Python syntax, prior tests, actual miniature Git dependency fixture and simulated orchestration tests passed. ZIP integrity passed.

- v10: actual GitHub commit/tree checked; 16 unique navigation contexts, 17 theorem anchors, 6 exact patch-context lines, 7 historical blob pins. Found global axiom catalog gap: 5,283 existing names plus two T3 names = expected 5,285. Added a guarded read-only scanner comparison and atomic catalog synchronization; miniature tests passed. See `GITHUB_COMPATIBILITY.md` inside the ZIP. Full clone still blocked by container DNS.

## Remaining / next pass

1. Reconcile the older v5 package if available (it was not recoverable in this session). Do not imply it is included.
2. Actual GitHub source compatibility review completed for relevant files. Next: inspect remaining release navigation/source-integrity tooling and integration with old v5 changes, including links and manifest behavior. Do not overwrite historical receipts. Full repository execution remains pending.
3. Check current Lean source patch and integration build on user's actual checkout; Lean/Lake were unavailable in the container. Fresh 78-declaration audit and smoke test remain pending. User can apply v10 locally, synchronize `AxiomAudit.lean` using `sync_catalog.py`, review and commit, obtain pinned Mathlib cache, then run `python3 verification/GRG-v1.0/verify_v1_release.py --output /tmp/grg-v1-verification` from clean checkout. A fresh candidate clone improves reproducibility. No successful fresh receipt exists yet. Cached binaries are permitted and not authenticated; this is not a full 5,283-declaration audit or historical numerical rerun.
4. Once actual logs are available, reconcile the real receipt, release notes, citation/version and final tag; do not promote pending status before evidence. Historical PUB05 numerical proposal regeneration remains separately unresolved.

## Boundaries

The final manuscript v1.0 is already editorially finalized. T1–T8 have existing checked counterparts in the historical receipt; the additional T3 bindings are proposed pending compilation. Preserve theorem identities, authorship and research provenance. Do not treat the broader atlas, empirical claims, external analytic estimates or entire declaration catalog as newly verified.
