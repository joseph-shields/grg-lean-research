# PUB02 — typed input validation

**Source:** supplied `sources/PUB02/code/recovery.py`, `integer`, `validated_times`, `parameters`, `residue` and `recover_exact` at lines 22–44 and 106–113. The frozen `sources/PUB02/source/paper.tex` describes the undamaged inverse and full-reading check at line 396. The Lean file is `Continuance/ScheduledRecovery/RecoveryValidation.lean`.

## What this layer accepts

`SourceScalar` distinguishes an ordinary integer, a Boolean and another scalar value. This reflects the source's explicit rejection of `bool` even though Python treats it as a subclass of `int`. The input collections here are **already materialized finite lists**. The model does not execute arbitrary Python iteration, `len` methods, integer subclasses or other object protocols.

The validator checks inputs in the source order:

| Order | Check | Lean result on failure |
| --- | --- | --- |
| 1 | $q$ is an integer other than Boolean and $q\ge2$ | `invalidModulus` |
| 2 | $\kappa$ is an integer other than Boolean and $\kappa\ge1$ | `invalidCoefficient` |
| 3 | Times are nonempty; scan each nonnegative integer time left to right; then require distinctness | `emptySchedule`, `invalidTime` or `repeatedTime` |
| 4 | Number of readings equals number of times | `valueCount` |
| 5 | Scan readings left to right; require ordinary integers and reduce each modulo $q$ | `invalidReading` |

The precedence theorems are `invalid_modulus_first`, `invalid_coefficient_second`, `empty_schedule_before_values`, `schedule_error_before_values`, `value_count_before_reading`, `reading_error_after_count` and `invalid_time_before_distinctness`. The two reading-prefix theorems show that a Boolean or other noninteger value after any valid integer prefix is the next rejected reading. Thus an invalid time is reported before a duplicate-time error, and a value-count mismatch before an invalid reading.

## Successful request contract

`validated_recovery_request_spec` proves that any successful result has $q\ge2$, $\kappa\ge1$, a nonempty distinct time list, exactly one parsed time per supplied time, exactly one normalized reading per supplied reading, equal schedule/reading lengths, and every normalized reading in $\{0,\ldots,q-1\}$. `normalize_reading_zmod` proves for every integer $y$ and positive $q$ that

$$((y\bmod q)\text{ as a natural number})\pmod q = y\pmod q.$$

`validate_recovery_integer_lists` proves that an ordinary integer-list request satisfying the source's numerical and schedule premises returns those same times in the caller's order and exactly the coordinatewise normalized readings. `normalized_readings_zmod` identifies the resulting list with the original integer word in $\mathbb Z/q\mathbb Z$. These facts supply the typed front end for the separate [[PUB02 - Exact recovery outcome proof|three-outcome scheduled recovery]] and [[PUB02 - Labelled schedule and replay proof|labelled replay]] proofs.

The [[PUB02 - Sorted labelled recovery bridge proof|sorted labelled bridge]] now proves that the validated caller-order pairs become exactly the earliest-time/lag record consumed by `sourceScheduledOutcome`; its typed runner checks all three outcomes and caller-order replay. This remains a formal model of ordinary tagged finite-list inputs, not a verified interpreter for arbitrary Python objects or exact exception messages. The [[PUB02 - Exact recovery control-flow audit|bounded source audit]] separately checks eleven actual validation-order controls and 2,140 source outcomes. Full Python semantics, distance/decoder software and independent review remain open.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]] · [[PUB02 - Exact recovery outcome proof|Outcome contract]]
