# PUB02 — Bézout coefficient loop

**Frozen claim:** `sources/PUB02/source/paper.tex` line 396 says the undamaged inverse combines sampling lags with extended Euclidean arithmetic. **Supplied code:** `sources/PUB02/code/recovery.py`, `bezout`, lines 85–98. The source files remain frozen.

## Domain checked here

`recover_exact` calls `bezout([q] + multipliers)` after validating $q\ge2$. Every multiplier is a residue in $\{0,\ldots,q-1\}$. Thus this call always supplies a nonempty list of **nonnegative integers**. The standalone Python function also accepts negative inputs; that broader behavior is outside this proof.

## Inner Euclidean loop

For current inputs $a,b$, the source keeps remainders $r_0,r_1$ and signed coefficients $s_0,s_1,t_0,t_1$. Lean's `euclidInvariant` states both equations

$$r_0=s_0a+t_0b,\qquad r_1=s_1a+t_1b.$$

The source assignment replaces $(r_0,r_1)$ with $(r_1,r_0\bmod r_1)$ and updates each coefficient row by subtracting the quotient times the second row. Lean proves the invariant and gcd survive every iteration. While $r_1>0$, the new remainder is strictly smaller, so the loop terminates. At exit, $r_1=0$ and $r_0=\gcd(a,b)$, with $r_0=s_0a+t_0b$. The source's negative-result correction is unreachable on the nonnegative domain above.

## Outer coefficient list

When a new value is appended, the Python code multiplies all existing coefficients by $s_0$ and appends $t_0$. `weightedSum` expresses their integer dot product with the values processed so far. Lean proves this update preserves one coefficient per value and makes that dot product equal the new gcd. Induction over the entire nonempty list proves `source_bezout_nonempty_correct`: the returned coefficient list has the input length, its weighted sum is the returned number, and that number is the left-to-right gcd. `source_bezout_gcd_eq_common_divisor` identifies it with the existing schedule-fibre gcd used in Theorem 2.2.

| Step | Lean declaration |
| --- | --- |
| Source initialization and two row equations | `euclidInitial`, `euclid_initial_invariant`, `euclidInvariant` |
| One Euclidean iteration | `euclidStep`, `euclid_step_preserves_invariant`, `euclid_step_preserves_gcd`, `euclid_step_decreases` |
| Termination and pair result | `euclidRun`, `euclid_run_spec`, `euclid_initial_result` |
| Coefficient list update | `weightedSum`, `weighted_sum_scale`, `weighted_sum_append_one`, `bezoutExtend`, `bezout_extend_correct` |
| Arbitrary nonempty nonnegative list | `source_bezout_nonempty_correct`, `source_bezout_gcd_eq_common_divisor` |

The formal file is `Continuance/ScheduledRecovery/BezoutLoop.lean`, imported by `Continuance.lean`. `python3 tools/check_pub02_bezout.py` independently checks the supplied Python function on **7,380** exhaustive small lists and four large exact lists. It compares the returned gcd with `math.gcd`, the coefficient count with the input length, and the exact dot product with the gcd. The source-hashed receipt is `verification/computations/PUB02-bezout-exact.json`.

The Lean model proves the arithmetic loop under nonnegative inputs and explains why its Python sign-correction branch is dormant in `recover_exact`. It does not formalize Python runtime semantics, the standalone negative-input cases, input validation, or the whole `recover_exact` return/exception path. Those remain separate software-review gates.

[[PUB02 - Scheduled recovery proof|Scheduled inverse]] · [[PUB02 - Labelled schedule and replay proof|Sorting and replay]] · [[PUB02 - Supporting claims and evidence|Paper-level evidence]]
