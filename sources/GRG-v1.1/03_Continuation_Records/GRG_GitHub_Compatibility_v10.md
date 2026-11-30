# Actual GitHub source compatibility audit — 30 November 2026

Repository: https://github.com/joseph-shields/grg-lean-research

Commit: `b1fb50ed16446bca3640b06a0d7fc0b367959006` (main); tree `872a337e32f2855df50d31651f923ffb9b723588`, 6,251 entries, not truncated. Reviewed via the GitHub connector, using commit-pinned raw source. No remote changes.

| Item | Result |
|---|---|
| Migration destinations | No existing v1.0 source, audit or release record at reviewed tree |
| Exact navigation replacement contexts | 16/16 unique occurrences across six files |
| Existing theorem anchors | 17/17 resolve uniquely at their existing line numbers |
| GoldenContinuation patch | All six old context lines match at lines 200–205 |
| Historical source/configuration/evidence pins | 7/7 match reviewed tree |
| Existing declaration catalog | 5,283 `#print axioms` commands |
| New T3 declarations | Not yet in repository-wide catalog |
| Repository-wide verifier | Explicitly requires equality of catalog and source declaration sets |
| Historical baseline manifest | GoldenContinuation is not a member; AxiomAudit is a permitted baseline change under migration register |

The source-level catalog gap is a concrete compatibility issue: adding T3 declarations without regenerating the catalog would cause `tools/verify.py` to fail its coverage gate. The supplementary `sync_catalog.py` uses the pinned repository scanner in read-only mode and requires the existing catalog to match its complete output except for precisely the two new T3 entries, or to be already synchronized. Expected count on this exact baseline after installation: 5,285. Do not present the updated catalog as a completed axiom audit.

Historical `tools/check_grg_v015_migration.py` writes logs under `verification/GRG-v0.15/`; do not rerun it merely to generate release evidence. Use the separate v1.0 runner and external output folder. The separate historical numeric failure remains unresolved. The broader v5 package has not been recovered.

All source comparison results are static checks; direct clone was blocked by container DNS, so a full checkout dry run and Lean build remain pending. The actual GitHub source was inspected, not replaced by a synthetic fixture; the new script's execution tests use miniature repositories and mocked scanner output, not a full clone.
