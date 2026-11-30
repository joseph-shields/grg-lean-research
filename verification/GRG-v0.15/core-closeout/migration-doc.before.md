# GRG v0.15 — enhanced definitions in the existing Lean framework

The GRG presentation extends the existing Continuance framework. Its definitions
and proof connections live under `Continuance.GRG`, imported by the normal
`Continuance.lean` entry point. The existing library definitions and seven-paper
claim registry are preserved. The Lean and Mathlib versions remain pinned.

The unchanged supplied paper, atlas and current reference documents are in
`sources/GRG-v0.15/01_Current/`. The source ZIP has SHA-256
`a4acac0436929fca24ad83c27e1a2b57a6c9f112ab9dab6c5eaecd593372948b`.
The copied source manifest lists the whole original archive; only its current
documents and entry/index files are copied into this working tree.

## Checked connections

| Address | Enhanced definition and checked result | Relationship to the existing framework |
| --- | --- | --- |
| T1 | Whole/signed-contrast equivalence, square identity and order-loss witness | The original ordered pair is recoverable exactly; unsigned residual area loses its sign. |
| T2 | Observation profiles, quotient equality, representation transport, finite-arity context congruence and partial-operation domains | Profiles are proved equivalent to the existing `NumberOcean.FutureEquivalent`; existing descent theorems supply the admissibility criterion. Fixed arguments are retained in the one-hole context actions. |
| T3 | Unit-copy recurrence, positive projective update, exact contrast contraction, logarithmic occurrence readout and explicit commuting polar factors | `copyUpdate` is the existing `NumberOcean.advance 1`. Its inverse proof is reused. The golden share uses the pinned Mathlib golden ratio. |
| T4 | Binary weight enumerator, unbounded code/E₈ lattice equivalence, rational inner-product scaling, reflection intertwining and exact existing-root round trips | The code lattice has the specified comparison parity. Doubled standard coordinates preserve the final sign choice. All 240 existing roots have valid code preimages of squared unscaled norm four; the existing table splits 112/128. |
| T5 | Nonempty loops change retained occurrence; four turns retain four; parity-fibre equivalence/cardinality and optimal binary encoding | The existing path executor carries the endpoint. A separate natural grade carries occurrence. The actual signed-turn endpoint fibre of a nonzero paired vector after n+1 turns is equivalent to n free bits, and no shorter fixed-length binary encoding suffices. This covers eight coordinates via four pairs. |
| T6 | Opposed commutator, quadratic mismatch kernel, exact tidal coefficient and the full previous tidal inverse | The conjugacy premise remains explicit. `tidalSkew` reuses the existing convention; `completeTidalInverse` re-exports the original theorem with all interval, regularity, positivity and initial-orientation hypotheses. |
| T7 | Uniform prime-power/LCM product identity and the normalized prime-power rounding bound | Prime-power contributions are retained individually. The LCM expansion uses pinned Mathlib facts. The product identity holds for natural N,b; the normalized bound requires b>0. |
| T8 | Square-root balance, lower bound and equality criterion | The displayed optimization is checked for x≥0 and m>0. Its analytic applications retain their source assumptions. |

The precise declaration names, source identities and limits are in
`project-records/grg-v015-migration.json`. This is a reviewed correspondence map;
its prose classification is not itself a Lean proof of statement correspondence.

## Coordinate and domain conventions

The source code lattice consists of z/√2, with integral z satisfying the binary
comparison code. `codePairMap` acts on unscaled rational z and divides each
sum/difference by two. Accordingly its dot product is half the unscaled dot
product, which is exactly the normalized Construction A metric. This is checked
symbolically for arbitrary rational vectors.

The unbounded integer lattice equivalence uses doubled output coordinates. Its
target consists of eight coordinates of uniform parity with total sum divisible
by four. Dividing those coordinates by two gives the usual integer-or-half-
integer, even-sum E₈ lattice. `codeLatticeEquiv` proves both directions with the
explicit inverse. This proof is not inferred from a finite sample.

Finite root certificates use ordinary kernel-reduced `decide`. No `sorry`,
additional axiom or `native_decide` is introduced.

## Scope still requiring a separate source connection

This migration establishes the connections listed above. It does not mark all
clauses of the much broader atlas formally complete. The remaining connections
include the vector polarization/reflection extension, full shortest-vector exhaustion and minimal-normal
arguments. The signed quarter-turn endpoint/parity connection is now checked
for nonzero integer paired vectors; the zero-vector exception is explicit.

The smooth curvature/holonomy example, exponential transport specialization,
constrained common-null quotient, helix/affine-grade expansions and later BG/R
examples also retain separate work. Existing concrete root reflections and tidal
proofs remain available in their original modules.

Physical clock/source calibration and the external analytic estimates behind
the Riemann comparison remain explicit research conditions. Proving T8's
elementary optimization does not discharge those estimates. The archive's older
proof-obligation register remains a historical checkpoint.

## Reproduce verification

From the proof-package root:

```sh
python3 tools/lean_declarations.py
.venv/bin/python tools/check_grg_v015_migration.py
```

The migration checker runs the normal build and every named public declaration's
transitive axiom audit. It verifies that all original library modules and pinned
metadata still match the pre-migration manifest, all copied current sources match
their original manifest, every T1–T8 address has audited declarations, and the
original registered claims still have their audited declarations. It also runs
the existing source-integrity and navigation checks. Its receipt hashes the live
migration inputs.

The broader `.venv/bin/python tools/verify.py` was also run. Its Lean and source
checks passed, but its PUB05 numerical proposal regeneration failed with
`Fresh source certificates differ from the kernel witness file`. The original
generated witnesses and historical proof receipt are preserved. The installed
NumPy is 2.4.6; the historical projection report records 2.5.3. An isolated 2.5.3
installation and single-thread retries also failed to reproduce the old proposal
bytes. The exact numerical-runtime cause remains unresolved. This is a separate
open reproducibility gate; the migration receipt explicitly reports that failure.

Evidence lives in `verification/GRG-v0.15/`. Earlier failed development attempts
are retained separately from successful build/audit receipts. The dated October
portable package remains a historical snapshot; this migration is in the live
`continuance-proof-packages` tree.

## Economical follow-up checks

Joe requested targeted checks and permitted condensation or rewrites when simpler.
The signed-turn follow-up checks only `Continuance.GRG.RetainedOccurrence` and its
19 new declarations. Earlier complete receipts retain their historical scope;
the source map and changed module now have a newer targeted receipt.

```sh
~/.elan/bin/lake build Continuance.GRG.RetainedOccurrence
~/.elan/bin/lake env lean verification/GRG-v0.15/T5-signed-turns/NewAxioms.lean
```

These commands reuse cached unchanged dependencies. They do not rerun the full
framework audit or the unresolved PUB05 numerical proposal regeneration.

The T4 reflection follow-up proves that the coordinate map intertwines
orthogonal reflections for arbitrary rational vectors and every nonzero normal.
The common 1/2 dot-product scale cancels in the reflection coefficient. Only
`Continuance.GRG.RootCarrier` and six new declarations were checked; evidence is
in `verification/GRG-v0.15/T4-reflections/`. Shortest-vector exhaustion and
minimum-generator source connections remain separate.

The T3 golden follow-up checks the printed logarithmic occurrence formula on
positive nonfixed trajectories, the fixed-orbit exception and absence of
nonfixed positive periods. The source flip/stretch factors are checked for
involution, orthogonality, symmetry, strict positive stretch, commuting product
and copy-square/stretch-square equality. Fourteen new declarations were audited
with only the golden module compiled. Evidence is in
`verification/GRG-v0.15/T3-golden-readout/`; no physical clock unit is inferred.
