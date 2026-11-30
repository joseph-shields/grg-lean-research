# GRG v0.15 — core T1–T8 proof index

**Core finish line: 8/8 checked.** This is the core T1–T8 scope selected on
30 November 2026. The explanatory geometry and expanded atlas are separate.
The enhanced definitions use the existing Continuance framework and its pinned
Lean/Mathlib versions.

Paper: [GRG condensed construction v0.15](../sources/GRG-v0.15/01_Current/GRG_Condensed_Construction_2026-11-29_v0.15.md).
The matching PDF/TeX and current atlas remain unchanged in the same directory.

| Address | Checked Lean entry points | Necessary scope/hypotheses |
| --- | --- | --- |
| T1 | [whole_square](../Continuance/GRG/WholeContrast.lean#L24), [quadratic_polarization](../Continuance/GRG/WholeContrast.lean#L67) | Real whole/contrast identity; quadratic norm reconstruction assumes the parallelogram law. |
| T2 | [profile_quotient_equality](../Continuance/GRG/RelationalDescription.lean#L53), [context_profile_congruence](../Continuance/GRG/RelationalDescription.lean#L114) | Fixed admitted operations/readings; partial-operation admissibility stays explicit. |
| T3 | [golden_contrast_iterate](../Continuance/GRG/GoldenContinuation.lean#L79), [golden_occurrence_readout](../Continuance/GRG/GoldenContinuation.lean#L98) | Positive initial ratio; occurrence readout excludes the fixed orbit and uses its initial contrast. |
| T4 | [standardShortestEquiv](../Continuance/GRG/RootCompletion.lean#L261), [codeShortestEquiv](../Continuance/GRG/RootCompletion.lean#L271), [eight_generators_reach_every_root](../Continuance/GRG/RootCompletion.lean#L306) | Specified comparison code, metric normalization and reflection generators; both entire shortest-vector sets have 240 elements. |
| T5 | [four_root_turns_retain_four](../Continuance/GRG/RootDynamics.lean#L51), [signed_turn_vector_encoding_optimal](../Continuance/GRG/RetainedOccurrence.lean#L234) | Positive unit grade; nonzero starting vector for the signed-turn endpoint/history count. |
| T6 | [opposed_exponential_commutator](../Continuance/GRG/GeometricResponse.lean#L91), [opposed_quarter_turn_commutator](../Continuance/GRG/GeometricResponse.lean#L98) | Actual exp(alpha K) in the two complex coordinate planes, with exchange reversing the generator. |
| T7 | [prime_power_valuation_identity](../Continuance/GRG/ArithmeticContinuation.lean#L110), [prime_power_rounding_bound](../Continuance/GRG/ArithmeticContinuation.lean#L179) | Natural N,b; normalized rounding bound requires b>0. |
| T8 | [square_root_balance](../Continuance/GRG/WholeContrast.lean#L35), [square_root_equality_iff](../Continuance/GRG/WholeContrast.lean#L46) | x>=0 and m>0; the analytic application retains its separate source estimates. |

The source map in `project-records/grg-v015-migration.json` lists additional
supporting declarations and source hashes. Paper-to-declaration correspondence
is reviewed; Lean checks the formal statements under their explicit hypotheses.
The links above are repository-relative and point to the exact current source lines.

## What the completion establishes

T1 includes vector polarization, norm reconstruction and hyperplane reflection.
T3 includes the exact logarithmic count, fixed-orbit exception, nonperiodicity
and the explicit commuting orthogonal/positive polar factors.

T4 now proves the universal minimum and exhaustive shortest-vector descriptions
on both integer coordinate lattices. Explicit bijections identify both complete
sets with the existing 240 roots. The standard split is 112+128 and the code split
is 16+224. Coordinate isometry/reflection intertwining and actual reachability
under the eight specified generators are checked. The small lookup arrays are
witnesses checked by the kernel; they do not replace the universal exhaustion proof.
Doubled standard norm eight and unscaled code norm four each represent squared
length two in the source normalization.

T5 checks closure and four-turn retained grade directly on the eight-coordinate
E₈ carrier, and connects signed-turn endpoint fibres to the optimal history-bit count.
T6 uses the actual exponential action, with multiplication by I identified with
the real quarter-turn, and checks the pi/2 commutator endpoint -I.

## Verification and reproduction

The milestone integration build passes. A selected transitive axiom audit passes
for **76 declarations**, covering **all 56 new declarations** in this closeout
and the entry points for all eight core results. Earlier T3/T4/T5 work retains its
separate targeted receipts. The global catalog contains 5,283 names; this is not
a claim of a fresh full 5,283-name audit. No new assumptions or proof bypasses
were added; the existing allowed foundational axioms remain unchanged.

```sh
~/.elan/bin/lake build
~/.elan/bin/lake env lean verification/GRG-v0.15/core-closeout/CoreAxioms.lean
```

Evidence: `verification/GRG-v0.15/core-closeout/receipt.json`, build logs and axiom
log. The old `current-migration-receipt.json` and other dated receipts retain their
historical input hashes; the new receipt binds the current core implementation.

## Outside the chosen finish line

The explanatory smooth metric/holonomy, conformal reconstruction, medium/flux,
helix/affine-history and other BG/R examples, and the atlas minimum-normal-count
expansion are not labelled complete here. Physical calibration and external
analytic estimates behind the Riemann comparison remain separate research inputs.
The core T8 optimization is not an unconditional RH proof.

The older PUB05 numerical proposal regeneration failure remains open and
unchanged. No numerical-suite rerun or certificate replacement was performed
for this closeout. Its historical failure and runtime investigation are preserved
in the earlier migration evidence. The source ZIP is unchanged, SHA-256
`a4acac0436929fca24ad83c27e1a2b57a6c9f112ab9dab6c5eaecd593372948b`.
