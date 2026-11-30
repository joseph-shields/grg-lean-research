# PUB02 — validated exact recovery wrapper

**Source:** frozen `sources/PUB02/source/paper.tex`, reference-algorithm paragraph at line 396; supplied `sources/PUB02/code/recovery.py`, `recover_exact` and its calls to `sequence_pair`, `bezout`, `backward` and `encode`. This page concerns the mathematical path **after** valid inputs have been converted to a nonempty schedule with modulus $q\ge2$, coefficient $\kappa\ge1$, distinct acquisition times, and one integer reading per time. It does not assert that every Python validation or exception branch has been formalized.

## What the code computes

Sort complete $(t,y_t)$ pairs. Let $t_0$ be the earliest time, and write each later time as $t_0+h_i$. The first reading fixes the first coordinate $a_0$ at time $t_0$. Each later reading has the form

$$y_{t_0+h_i}=u_i a_0 + A_{h_i}f_0\pmod q.$$

The code passes $[q,A_{h_1}\bmod q,\ldots,A_{h_r}\bmod q]$ to its Bézout routine. `modular_lag_weight_fast_pair` connects each reduced multiplier with the first coordinate of the checked `sequence_pair` binary loop. `modular_lag_weights_common_divisor` proves that reducing these multipliers does not change the obstruction

$$g=\gcd(q,A_{h_1},\ldots,A_{h_r}).$$

When $g=1$, `source_bezout_indexed` extracts the **actual returned coefficient list** and its integer combination. `source_modular_lag_combination` casts that combination into $\mathbb Z/q\mathbb Z$, producing

$$\sum_i c_i A_{h_i}=1\pmod q.$$

Thus the code's weighted sum of later-reading residuals gives $f_0$. `recover_lag_from_residue_combination` proves this directly in Lean. `source_bezout_recovers_schedule` applies the established inverse shift to return the initial state for **every attained record** of a gcd-one schedule. The existing `recover_schedule_uses_backward_formula` identifies that final inverse shift with the closed coordinates used by `backward`.

## Why the full replay matters

For a supplied record that might not come from any state, the arithmetic still constructs a candidate. `source_bezout_replay_iff_attained` proves that replaying **all** scheduled readings from that candidate succeeds exactly when the record is attainable. This is the mathematical success versus inconsistency split. The separate [[PUB02 - Labelled schedule and replay proof|labelled-order proof]] shows that sorting complete pairs preserves fitting and that replay in the caller's original order is equivalent for equal-length inputs. Together, these results cover the validated mathematical return path. They do not model Python's evaluation order, input object types, error-message text or all exception branches.

| Code operation | Checked mathematical evidence |
| --- | --- |
| `sequence_pair(kappa, lag, q)[0]` | `fast_pair_source_bits_correct`, `modular_lag_weight_fast_pair` |
| `bezout([q] + multipliers)` | `source_bezout_nonempty_correct`, `source_bezout_indexed`, `source_modular_lag_combination` |
| gcd-one branch and weighted residual sum | `modular_lag_weights_common_divisor`, `recover_lag_from_residue_combination`, `source_bezout_recovers_schedule` |
| `backward((a0,f0),t0,q,kappa)` | `recover_schedule_uses_backward_formula` |
| full `encode` comparison | `source_bezout_replay_iff_attained`, `sorted_labelled_record_iff_original_replay` |

The [[PUB02 - Exact recovery control-flow audit|source-order control-flow audit]] separately records validation and exception precedence and a bounded independent comparison with all-state enumeration. It supplies finite software evidence for 2,140 declared outcomes; the universal Lean theorem above retains its mathematical scope.

The [[PUB02 - Exact recovery outcome proof|three-way Lean outcome contract]] now applies the actual coefficient tail to a typed complete scheduled record and proves the ambiguous, recovered and inconsistent cases, including soundness of any returned state. It begins after validation and keeps Python object handling separate.

**Remaining gates:** prove source-to-Lean behavior for validation, integer and Boolean input distinctions, exception ordering and return values on unrestricted inputs. The standalone negative-input `bezout` branch, distance methods and bounded damage decoder need separate software refinement. Independent mathematical and software review and native Obsidian visual inspection also remain open. The frozen eleven PUB02 numbered results remain checked; this page strengthens a supporting algorithm claim and makes no whole-paper completion claim.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Bezout loop implementation proof|Bézout loop]] · [[PUB02 - Scheduled recovery proof|Scheduled inverse]] · [[PUB02 - Supporting claims and evidence|Evidence map]]
