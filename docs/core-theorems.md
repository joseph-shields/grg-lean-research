# Core theorem index

[Overview](../README.md) · [Verification](verification.md) · [Research guide](README.md)

The [GRG v1.1 manuscript](../sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.pdf)
uses stable addresses T1–T8. The table links each named core result to its formal
Lean entry points and principal assumptions. All eight core addresses have
checked counterparts. Additional explanatory geometry and atlas expansions have
separate status in the [verification guide](verification.md).

| Address | Result | Lean entry points | Principal scope and hypotheses |
| --- | --- | --- | --- |
| T1 | Whole and signed difference | [whole_square](../Continuance/GRG/WholeContrast.lean#L24), [quadratic_polarization](../Continuance/GRG/WholeContrast.lean#L67) | Real whole/contrast identity; quadratic norm reconstruction assumes the parallelogram law. |
| T2 | Sufficient relational description | [profile_quotient_equality](../Continuance/GRG/RelationalDescription.lean#L53), [context_profile_congruence](../Continuance/GRG/RelationalDescription.lean#L114) | Fixed admitted operations/readings; partial-operation admissibility stays explicit. |
| T3 | Golden continuation | [golden_contrast_iterate](../Continuance/GRG/GoldenContinuation.lean#L79), [golden_occurrence_readout](../Continuance/GRG/GoldenContinuation.lean#L98), [ratio_update_fixed_iff](../Continuance/GRG/GoldenContinuation.lean#L204), [positive_ratio_fixed_iff](../Continuance/GRG/GoldenContinuation.lean#L232) | Both algebraic fixed ratios are classified; the positive one is unique. Positive initial ratio; occurrence readout excludes the fixed orbit and uses its initial contrast. |
| T4 | Equivalent E8 completion | [standardShortestEquiv](../Continuance/GRG/RootCompletion.lean#L261), [codeShortestEquiv](../Continuance/GRG/RootCompletion.lean#L271), [eight_generators_reach_every_root](../Continuance/GRG/RootCompletion.lean#L306) | Specified comparison code, metric normalization and reflection generators; both entire shortest-vector sets have 240 elements. |
| T5 | Retained occurrence | [four_root_turns_retain_four](../Continuance/GRG/RootDynamics.lean#L51), [signed_turn_vector_encoding_optimal](../Continuance/GRG/RetainedOccurrence.lean#L234) | Positive unit grade; nonzero starting vector for the signed-turn endpoint/history count. |
| T6 | Ordered exponential comparison | [opposed_exponential_commutator](../Continuance/GRG/GeometricResponse.lean#L91), [opposed_quarter_turn_commutator](../Continuance/GRG/GeometricResponse.lean#L98) | Actual exp(alpha K) in the two complex coordinate planes, with exchange reversing the generator. |
| T7 | Prime-power valuation identity | [prime_power_valuation_identity](../Continuance/GRG/ArithmeticContinuation.lean#L110), [prime_power_rounding_bound](../Continuance/GRG/ArithmeticContinuation.lean#L179) | Natural N,b; normalized rounding bound requires b>0. |
| T8 | Square-root optimization | [square_root_balance](../Continuance/GRG/WholeContrast.lean#L35), [square_root_equality_iff](../Continuance/GRG/WholeContrast.lean#L46) | x>=0 and m>0; equality at m=sqrt(x) is attained for x>0. At x=0 the infimum is zero. The analytic application retains its separate source estimates. |

## Reading the formal statements

Follow an entry point to its source declaration, then read the definitions it
uses. Formal hypotheses belong to the result: a proof establishes the encoded
statement under those hypotheses. The
[source map](../project-records/grg-v015-migration.json) records further supporting
declarations and source identities. The manuscript-to-declaration correspondence
is documented separately from kernel checking of the Lean proof.

## Coordinate and history conventions

For T4, doubled standard E₈ coordinates have integer squared norm eight;
unscaled Construction A coordinates have squared norm four. Both correspond to
squared length two in the manuscript's normalized metric. The formalization
proves the lattice minima and exhausts both shortest-vector sets, with explicit
bijections to the 240-root carrier. The two splits are 112+128 and 16+224.
Coordinate isometry, reflection correspondence, and reachability under the eight
specified generators are checked.

For T5, four quarter-turns return the root configuration while a positive unit
occurrence grade advances by four. When the complete signed word must be
recoverable, the fixed-length endpoint fibre has the stated optimal binary
encoding. The nonzero-vector condition is explicit.

For T6, the exponential is represented on two complex coordinate planes.
Multiplication by I supplies the real quarter-turn; exchange reverses the two
generators. The closed comparison and its pi/2 endpoint are checked on that
representation.

## Evidence

The [v1.1 update record](grg-v1.1.md) binds the current paper to this index and
records the targeted module/root compilation, 78 selected axiom checks and
unique-positive-fixed-ratio check. The [current source map](../project-records/grg-v1.1.json)
extends the historical correspondence with the two T3 declarations.

The historical [core receipt](../verification/GRG-v0.15/core-closeout/receipt.json) records the
integration build and 76 selected transitive axiom checks. The exact selection is
in [CoreAxioms.lean](../verification/GRG-v0.15/core-closeout/CoreAxioms.lean).
See [verification and scope](verification.md) for reproduction commands,
historical evidence, and the separate numerical reproducibility issue.
