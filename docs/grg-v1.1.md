# GRG v1.1 update record

[Overview](../README.md) · [Core theorem index](core-theorems.md) · [Verification](verification.md)

The current manuscript is **The governing construction, v1.1**, dated 30 November
2026. Read the [PDF](../sources/GRG-v1.1/05_Final_Editorial/GRG_Governing_Construction_v1.1.pdf),
[Markdown](../sources/GRG-v1.1/05_Final_Editorial/GRG_Governing_Construction_v1.1.md),
or [authoritative LaTeX](../sources/GRG-v1.1/05_Final_Editorial/GRG_Governing_Construction_v1.1.tex).
The supplied [editorial record](../sources/GRG-v1.1/01_Final_Manuscript/GRG_v1.1_Editorial_Verification.md)
retains the checks and limitations reported by the manuscript's preparation environment.

## Final editorial refinement

The current paper includes the targeted final editorial refinement, with
clearer contribution/T2/T4/T5 statements, a stronger T3–T4 transition, three
compact vector diagrams, and a verification paragraph synchronized with the
recorded 78-check result. The [justified change log](../sources/GRG-v1.1/05_Final_Editorial/GRG_v1.1_Final_Editorial_Changes.md)
and [document-only receipt](../verification/GRG-v1.1/final-editorial/receipt.json)
record this refinement. The regenerated PDF has 12 A4 pages; the original
11-page PDF and source bundle remain unchanged. No Lean rerun was needed.

## Paper and proof correspondence

All eleven tagged equations, T1–T8 and S1–S3, match the preserved v0.15 LaTeX
when whitespace is normalized. The v1.1 Markdown and LaTeX tagged equations also
match. The companion atlas remains **v0.15**, byte-identical to the archived
atlas; an editorial manuscript update does not create a new atlas edition.

The revised exposition classifies the golden ratio map's two real fixed ratios
and clarifies its unique positive fixed ratio. Two supplemental declarations now
formalize those clauses:

- [ratio_update_fixed_iff](../Continuance/GRG/GoldenContinuation.lean#L204)
- [positive_ratio_fixed_iff](../Continuance/GRG/GoldenContinuation.lean#L232)

The [T3 audit and example](../verification/GRG-v1.1/T3FixedPoints.lean) checks their
transitive axioms and unique positive existence. The source change derives from
the T3 patch supplied in the handoff; its edition comments now refer to v1.1.

For T8, the paper correctly distinguishes the minimum for positive x from the
unattained infimum at x=0 over m>0. The existing Lean identity, lower bound and
equality characterization retain their nonnegative-x domain. No new analytic
or Riemann-hypothesis result is claimed.

The [current source map](../project-records/grg-v1.1.json) records exact manuscript
hashes and declaration correspondence. The [core index](core-theorems.md) records
the hypotheses. The original paper cites its historical baseline commit and
receipt; those references are preserved as provenance.

## Historical initial v1.1 integration checks

These measurements describe the supplied manuscript and original v1.1
integration; the later editorial refinement has its separate receipt above.

| Check | Result |
| --- | --- |
| Supplied ZIP integrity and its 18 listed file checksums | Passed |
| Current PDF, Markdown and LaTeX identities | Match the supplied editorial record |
| Eleven tagged equations: v0.15 to v1.1, and Markdown to LaTeX | Unchanged |
| Atlas identity | Unchanged v0.15 |
| PDF edition and contents | v1.1, 11 A4 pages; T1–T8 present; first page visually inspected |
| Changed T3 module and root importer | Compiled with pinned Lean 4.34.1 and existing dependency cache |
| Selected transitive axiom checks | 78 passed: 76 historical selections plus two new T3 declarations |
| Unique-positive-fixed-ratio example | Passed |
| Current navigation, declaration anchors and Markdown tables | Passed |

The [Lean receipt](../verification/GRG-v1.1/lean-receipt.json) records commands,
input hashes, compiler, timings and cache paths. All other project library
sources, the root importer and pinned Lake metadata matched the existing cache
workspace before these checks. Only the changed module and root importer were
recompiled. This is targeted verification with reused compiled dependencies,
not a fresh full Lake rebuild or full-catalog audit. The catalog now lists
5,285 names; its generation is separate from auditing all those names.
The [source/navigation receipt](../verification/GRG-v1.1/source-and-navigation.json)
records the document checks. Historical evidence is preserved unchanged.

To reproduce using the normal pinned Lake build from the repository root:

```sh
lake exe cache get
lake build
lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
lake env lean verification/GRG-v1.1/T3FixedPoints.lean
```

## Complete handoff and historical tooling

The [original v1.1 ZIP](../archives/GRG_Complete_Final_Handoff_v1.1.zip) and
[all extracted material](../sources/GRG-v1.1/) are preserved, including continuation
records and older nested update packages. The nested v11 installer still pins
v1.0 manuscript files. It was archived unchanged and was not run against this
v1.1 edition; the current source map deliberately binds v1.1 instead. Do not
apply the historical packages sequentially over the current repository.

The older PUB05 floating-point proposal reproduction failure remains unresolved
and was not rerun. Expanded geometry, external analytic estimates, physical
calibration and independent review retain the separate boundaries in the
[verification guide](verification.md).
