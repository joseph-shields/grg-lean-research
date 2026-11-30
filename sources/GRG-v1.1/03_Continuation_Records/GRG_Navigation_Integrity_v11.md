# v11 — navigation and historical manifest compatibility

Reviewed repository commit `b1fb50ed16446bca3640b06a0d7fc0b367959006`; tree `872a337e32f2855df50d31651f923ffb9b723588`. No remote writes.

## Actual GitHub inspection

All 95 local Markdown link destinations in the six migration-target documents exist in the reviewed tree: README.md (17), docs/README.md (12), docs/core-theorems.md (26), Continuance/GRG/README.md (13), docs/archive.md (15), docs/verification.md (12). These counts include file and directory destinations, not fragment validation; v10 separately matched all 17 existing Lean anchors. New destinations are checked by the local preflight after application.

The v0.15 migration registry names fourteen source files. Its baseline hash list has 442 entries, allowing historical changes only to Continuance.lean and AxiomAudit.lean. Of the eight existing files changed by the release, only AxiomAudit.lean is in that baseline, and is explicitly exempt. GoldenContinuation.lean was added after the baseline. The 498 source-import records and nineteen authorized-edit records have no overlap with the eight modified paths. The reading receipt lists eighteen paths relative to the reading directory; its README.md is reading/README.md, not the changed root README.md. The actual repository tree contains these reading copies. This establishes compatibility of the recorded path scopes, not validation of all recorded hashes against a checkout.

Legacy tools/verify.py uses `/home/joe/Work/Continuance_Papers_Obsidian` as READING and `/home/joe/Downloads/Continuance_Seven_Papers_Obsidian_Markdown.zip` to compare originals. The original archive is not in the reviewed repository tree. Do not treat the old verifier as portable or rewrite its historical receipts. The new preflight checks committed reading-copy hashes, not archive-member identity. Historical tools/check_pdf_manifest.py rehashes named working PDF manifests; it remains untouched. PUB05 numerical reproduction is still separately unresolved.

## Added preflight

- Verifies installed release runner bytes against the package and calls its input identity checks, independently pinned historical and release records.
- Rechecks preserved legacy sources, historical GRG manifest hashes and byte sizes, authorized source changes, and committed reading-copy hashes without writing logs in the repository.
- Checks relative links, local line anchors and named Lean declarations, and rectangular tables in eight release documents. This is a targeted Markdown check, not a general Markdown renderer, Obsidian navigation audit or repository-wide link validator.
- Requires the catalog to match the repository's pinned scanner. Emits a JSON report with independent per-stage results and nonzero failure exit; no successful Lean check is implied.

All five Python test scripts passed on local fixtures. The new tests cover link targets, directories, declaration anchor mismatch, missing/outside links, table widths, source mutation, authorized edit, unauthorized edit, reading mismatch and manifest tampering. The full candidate checkout has not been materialized or executed; the preflight has not run against all actual files. Lean and Lake remain unavailable here. The original v5 package is not included. Review the actual local preflight and then the fresh Lean receipt before publishing.
