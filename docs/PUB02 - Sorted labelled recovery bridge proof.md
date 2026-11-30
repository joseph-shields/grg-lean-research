# PUB02 — sorted labelled recovery bridge

**Frozen claim:** Theorem 2.2 proof, `sources/PUB02/source/paper.tex` lines 139–153. **Supplied code:** `sources/PUB02/code/recovery.py`, `recover_exact` lines 113–128. The Lean file is `Continuance/ScheduledRecovery/LabelledScheduleBridge.lean`. Source paper and Python remain frozen.

## From caller order to earliest-time lags

After validation, the source reduces each reading modulo $q$, zips each value with its acquisition time, and sorts the **whole** $(t,y)$ pairs. Lean's `sorted_labelled_nonempty` proves a validated nonempty word still has a first pair after sorting. `sorted_labelled_first_le_tail` proves that pair's time $t_0$ is no later than any remaining time. The remaining lags $h_i=t_i-t_0$ are therefore nonnegative and satisfy $h_i+t_0=t_i$ exactly.

`lagsFromLabelled` constructs those lags; `recordFromLabelled` stores the first value and every later value at matching finite indices. `fits_labelled_iff_schedule_record` proves that a state fits **every sorted labelled pair** exactly when its mathematical `scheduleRecord` equals this stored record. `sorted_labelled_schedule_iff_caller_replay` combines that fact with the earlier permutation proof: equality of the scheduled record is equivalent to replaying every reading in the caller's **original order**.

## Three outcomes after successful validation

`runValidatedScheduledOutcome` is a pure typed function that sorts the canonical labelled word and invokes the checked [[PUB02 - Exact recovery outcome proof|three-outcome scheduled inverse]] on its earliest-time/lag record. Its `none` case makes the function total on manually constructed empty requests; `validated_run_has_outcome` proves this case cannot occur after successful validation.

| Mathematical condition for a successfully validated request | Checked result |
| --- | --- |
| $\gcd(q,A_{h_1},\ldots,A_{h_r})\ne1$ | `validated_run_ambiguous`: ambiguity is reported before consistency. |
| Gcd one, and some state generates all caller-order readings | `validated_run_attained`: the exact generating state is returned. |
| Gcd one, and no state generates all caller-order readings | `validated_run_inconsistent`: inconsistency is reported after replay. |
| The runner returns state $x$ | `validated_run_recovered_replays`: $x$ reproduces all caller-order readings. |

`validated_request_sorted_pairs` connects the prior [[PUB02 - Typed input validation proof|typed validator]] to this representation. The proofs are general for any finite validated list, positive modulus, and nonnegative acquisition times; they do not rely on the bounded Python test domain. The separately source-hashed [[PUB02 - Exact recovery control-flow audit|independent finite audit]] compared 2,140 actual Python return/exception outcomes against all-state enumeration in its declared 240 settings.

**Scope limit:** this establishes the typed mathematical path from validated finite lists through sorting, Bézout recovery and complete replay. It does not formalize arbitrary Python object iteration, integer subclasses, exception text, or a Python interpreter refinement of every source operation. Standalone negative-input Bézout, distance/decoder implementation correspondence, independent software and mathematical review, and native Obsidian visual QA remain open. The frozen eleven PUB02 numbered results remain checked; the paper as a whole remains open.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]] · [[PUB02 - Typed input validation proof|Input contract]] · [[PUB02 - Exact recovery outcome proof|Outcome contract]]
