# Verification and scope

[Overview](../README.md) · [Core theorems](core-theorems.md) · [Research guide](README.md)

## Formal coverage

The eight core GRG results T1–T8 have checked Lean counterparts. Their exact
declarations and principal hypotheses appear in the [core index](core-theorems.md).
The correspondence between manuscript wording and a formal statement is
documented and reviewed; Lean checks the formal statement encoded in the source.

The historical v0.15 core milestone contains:

| Check | Recorded result |
| --- | --- |
| Integrated Lean build | Passed |
| Selected transitive axiom checks | 76 passed |
| Declarations introduced in that milestone | All 56 included in the selected audit |
| Core result addresses represented in the audit | T1–T8 |

The [receipt](../verification/GRG-v0.15/core-closeout/receipt.json),
[build log](../verification/GRG-v0.15/core-closeout/integration-build.log), and
[axiom log](../verification/GRG-v0.15/core-closeout/axioms.log) record the scope
and source identities. Earlier milestones have their own dated receipts.

The complete declaration catalog contains 5,285 names, including the two v1.1
T3 additions. That catalog count does not represent a fresh full-catalog audit at the core milestone. The selected
audit checks transitive dependencies against the recorded foundational allowance:
`propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce the core checks

From the repository root, with elan and Git installed:

```sh
lake exe cache get
lake build
lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
lake env lean verification/GRG-v1.1/T3FixedPoints.lean
```

The toolchain and dependency revisions are pinned in the Lake metadata.
[CoreAxioms.lean](../verification/GRG-v0.15/core-closeout/CoreAxioms.lean)
shows the exact audit selection. [AxiomAudit.lean](../AxiomAudit.lean) provides
the complete catalog for a separate full audit.

For development, compile the affected module and check new declarations first;
the [contribution guide](../CONTRIBUTING.md) describes that workflow.

## v1.1 targeted checks

The changed T3 module and root importer were compiled using the pinned toolchain
and cached dependencies from a workspace whose other library sources and Lake
metadata were byte-identical. The 76 historical selected declarations were
rechecked, followed by the two new fixed-ratio declarations and a unique positive fixed-ratio
example: **78 selected axiom checks passed**. All reported dependencies
are within `propext`, `Classical.choice`, and `Quot.sound`.

The [new receipt](../verification/GRG-v1.1/lean-receipt.json) records input hashes,
commands, toolchain, cache paths and timings. This was targeted compilation and
import checking with reused artifacts; it was not a fresh full Lake rebuild,
full-catalog audit, or numerical-suite run. Historical receipts remain unchanged.
The [update record](grg-v1.1.md) documents manuscript continuity and source bindings.

The final manuscript editorial refinement changes prose and illustrations only.
Its [document receipt](../verification/GRG-v1.1/final-editorial/receipt.json) records
unchanged tagged identities, paired sources and regenerated PDF checks; it
reuses the existing proof evidence without claiming a new Lean run.

## Mathematical and physical boundaries

The core proofs retain the manuscript's explicit domains and assumptions.
For example, the occurrence readout requires a nonfixed positive trajectory;
the history-bit bound requires a nonzero starting vector; and the normalized
rounding bound requires positive amplification.

Explanatory smooth geometry, holonomy, conformal reconstruction, additional
atlas expansions, and physical calibration have separate status. T8 checks
the stated square-root optimization. The external analytic estimates used in
its Riemann comparison are not discharged by that optimization proof.
Independent mathematical review and empirical validation remain separate from
Lean compilation.

## Numerical reproducibility

The earlier PUB05 numerical proposal regeneration check remains unresolved:
new floating-point proposals did not reproduce the saved certificate bytes.
The [failure record](../verification/GRG-v0.15/full-verifier-first-failure.json)
and historical certificates are preserved. Matching the recorded NumPy version
also did not resolve the discrepancy. The exact rational Lean witnesses retain
their own checked scope.

Consequently, the broader numerical verifier is not represented as passing.
Numerical computations, symbolic checks, formal proofs, and physical observations
are identified separately in the research record.

## Reading historical receipts

A receipt describes its recorded inputs at a particular checkpoint. Earlier
receipts may include original machine paths or hashes of documents subsequently
edited for navigation. The [initial snapshot metadata](../packaging/snapshot.json)
records packaging changes and preserves the earlier README. Git history records
later documentation revisions. Neither packaging nor editorial changes constitute
a fresh Lean or numerical verification run.
