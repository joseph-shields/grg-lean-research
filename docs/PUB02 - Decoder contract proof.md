# PUB02 — decoder outcome contract

**Scope:** The mathematical three-outcome decoder and a source-shaped typed
validation, row, observation, cap and search path are Lean checked for finite
lists of ordinary tagged scalars. The unchanged Python implementation is
compared with an independent oracle over an explicit finite domain. Python
semantics on arbitrary inputs are not formalized in Lean.

## What the decoder promises

For each initial state, compute its record at the known labelled times. A
`None` observation is an erasure. At other positions, count disagreements
with the received residue. A state **fits** when that count is at most the
declared substitution budget. There are exactly three possible answers:

| Number of fitting states | Required outcome |
| ---: | --- |
| 0 | `InconsistentRecord` |
| 1 | Return that state |
| 2 or more | `AmbiguousRecord` |

The separate work cap is checked **before** searching: if $q^2$ exceeds
`max_states`, the source raises `WorkLimit`. At equality it searches. The
default cap is $10^6$ states. For a valid request under the cap, the result
does not depend on the order in which the states are scanned.

## Lean proof

`DecoderContract.lean` defines `fittingStates` and `finiteDecode`, which
classify the finite set by zero, one or multiple fits. Lean proves that a
singleton return fits and excludes every other state; conversely a unique fit
is returned. It proves that inconsistency means **no** fit and ambiguity
means **two distinct** fits. `finiteDamageDecode` instantiates this contract
with the same `sampledRecord` and `fitsDamagedRecord` predicates as PUB02
Theorem 5.3. Under the theorem's uniform damage condition, an actually sent
state within budget is returned.

| Proof job | Lean declaration |
| --- | --- |
| Returned candidate fits and is unique | `finiteDecode_unique_sound`, `finiteDecode_unique_only`, `finiteDecode_unique_complete` |
| No-candidate and multiple-candidate outcomes | `finiteDecode_inconsistent_iff`, `finiteDecode_ambiguous_iff` |
| Actual labelled-record contract | `finiteDamageDecode_unique_iff`, `finiteDamageDecode_inconsistent_iff`, `finiteDamageDecode_ambiguous_iff` |
| Correct recovery under Theorem 5.3 assumptions | `finiteDamageDecode_returns_actual` |

`DecoderLoop.lean` closes the two decision gaps in that specification. For a
candidate, each Boolean flag means one visible disagreement, with erased
positions represented by `false`. `mismatchCount_damage_flags` proves that
these flags count exactly the non-erased substitution positions in the paper's
labelled-record definition. The source-shaped counter stops at the first
count above the budget. `countUntilExceeded_le_iff` proves that this early
exit accepts exactly when counting **all** flags would accept. The outer scan
stores its first fitting state and returns ambiguity at the second.
`scanCandidates_none` proves its three outcomes from the filtered candidate
list. `scanCandidates_eq_finiteDecode` then proves that enumerating every
canonical state exactly once gives the existing finite-set contract, regardless
of enumeration order. `boundedScan_eq_finiteDecode` composes both early exits,
and `boundedDamageScan_eq_finiteDamageDecode` identifies the result with the
actual `sampledRecord` and `finiteDamageDecode` contract for every finite
label type, modulus and natural budget.

For example, if the budget is one and the flags are
`[true, false, true, false]`, the counter stops at two; the full count is
also two, so either path rejects the candidate. With `[true, false, false]`,
both paths accept it.

## Typed source path

`DecoderSourceBridge.lean` follows the source's post-validation computation:

1. **Compute a row.** `sourceDecoderRow` forms
   $(A_{t+1}-\kappa A_t,A_t)$ from the checked binary loop.
   `source_decoder_row_eq_matrix_row` identifies it with the first row of
   $U^t$ for every positive modulus, including composite moduli.
   `source_decoder_row_reading` identifies its value on a state with the
   actual sampled reading.
2. **Keep each label.** The decoder builds the row list once before scanning
   states, then zips it with the equal-length observation list in caller order.
   `zip_ofFn` proves that the pair at index $i$ retains that index.
   `source_decoder_flags_eq` proves `None` contributes no mismatch and a
   present observation is compared with the actual reading.
3. **Count visible errors.** `source_decoder_mismatch_count` equates the zipped
   flags with the cardinality of the paper's labelled non-erased substitution
   set.
4. **Scan all states.** The nested source order runs $a=0,\ldots,q-1$, then
   $f=0,\ldots,q-1$. `sourcePairEquiv`, `source_state_list_nodup` and
   `source_state_list_complete` prove this computable list visits every
   modular state once. `source_decoder_scan_eq_damage` combines that list,
   the flags and both early exits to obtain exactly `finiteDamageDecode`.
5. **Apply the cap first.** `sourceCappedDecoder` checks $q^2$ before searching.
   A lower cap returns `workLimit`; equality and larger caps return the proved
   decoder outcome. A direct Lean execution with $q=2$, one time-zero
   observation of zero and no substitutions returned `workLimit` at cap 3 and
   `ambiguous` at cap 4. The executable inputs are in
   `verification/PUB02-decoder-typed-cap.lean` and the main verifier checks both
   outputs.

## Typed input validation and complete path

`DecoderValidation.lean` starts from materialized finite lists of tagged
ordinary integers, Booleans or other scalar values. It follows the supplied
`decode` validation order:

| Check in source order | Lean result |
| --- | --- |
| $q\ge2$, $\kappa\ge1$, nonnegative error budget, cap $\ge1$ | Invalid scalar inputs are rejected before later checks. |
| Nonempty, nonnegative, distinct acquisition times | The successful list retains caller order and has no duplicates. |
| One observation per time | A count error precedes inspection of any reading. |
| Each reading is `None` or an integer reduced modulo $q$ | Erasures stay in place; successful present values lie in $[0,q)$. |
| $q^2$ work cap, then state scan | The accepted request runs through `sourceCappedDecoder`. |

`ValidatedDecoderRequest` carries those length and residue facts as proofs.
`run_validated_decoder_refuses` proves that a cap below $q^2$ stops before
the search; `run_validated_decoder_decides` proves that an adequate cap returns
the established `finiteDamageDecode` result. `runRawDecoder` presents the
invalid-input, work-limit and three decision categories, with the corresponding
`run_raw_decoder_*` theorems. `parse_decoder_observations_integer_list` states
coordinatewise normalization for every optional ordinary-integer list.

The verifier executes 13 typed invalid-input/precedence controls and two
accepted cap outcomes from `verification/PUB02-decoder-validation-eval.lean`.
The independent Python checker executes the corresponding 13 invalid-input
controls against the unchanged source. These finite controls supplement the
general Lean theorems; they do not prove Python object coercion, arbitrary
sequence behaviour, exact exception strings or runtime complexity. The
fast-doubling arithmetic is proved in [[PUB02 - Fast doubling implementation proof]].

## Source implementation check

`sources/PUB02/code/recovery.py` lines 190–222 validate $q$, $\kappa$,
error budget, cap, distinct times, observation length and residues. They
check $q^2>\texttt{max\_states}$ before the search. The nested loops visit
each canonical state $(a,f)$ exactly once. A `None` position is skipped;
other mismatches are counted. Once the count exceeds the budget, further
readings cannot make that state fit, so the inner loop may stop. The first
fit is saved; a second fit raises ambiguity immediately. After the loops,
no saved fit raises inconsistency, and one saved fit is returned.

The source-bound independent checker `tools/check_pub02_decoder.py` imports
the unchanged source module and calls its `decode` function. Its oracle forms
records by direct pair iteration, enumerates every state and counts visible
disagreements without calling the source's `encode`, `row` or fast-doubling
routine. It compares outcomes for $q=2,3,4,5$, $\kappa=1,2$, all schedules
of one to three times chosen from 0–4 plus an unsorted schedule, all
residue-or-erasure observation words, and budgets 0–3. Extra cases cover
noncanonical integer readings, 13 invalid-input controls and the cap below,
at and above $q^2$.
The exact source hash, domain and outcome counts are in
`verification/pub02-decoder-audit.json`.

## Python object boundary audit

The Lean validator starts with materialized finite lists and ordinary tagged
scalars. Python's `Sequence[int]` annotations do not enforce those types at
runtime. The separate source-hashed
`verification/pub02-decoder-object-boundary.json` records ten deterministic
calls to the unchanged `decode` function:

| Input behavior | Observed source result | Boundary shown |
| --- | --- | --- |
| Tuple or list of ordinary times/readings | The same unique state `(0, 0)` | Standard finite data agree. |
| Iterator of times | The same unique state | `validated_times` first materializes `tuple(times)`. |
| Iterator of readings | `TypeError` at `len(observed)` | The observation input must support length before iteration. |
| Integer subclass changes `%` for a reading | `InconsistentRecord` from a returned residue of 99 modulo 2 | The source does not force ordinary integer remainder semantics. |
| Integer subclass raises during `<` | Its `RuntimeError` propagates | The bound check invokes the object's method. |
| Two distinct integer subclasses compare and hash equal | Duplicate-time `ValueError` | `set(result)` uses Python equality and hashing. |
| Modulus subclass changes `q*q` | `WorkLimit` reports the altered product | The cap expression invokes the object's multiplication. |
| Reading object reports length one but yields two valid values | Search uses the first value and returns ambiguity | The source does not recheck length after normalization; `zip` truncates. |
| Same object yields an invalid second value | Reading `ValueError` before the cap | Normalization visits both yielded values, even though the scan would zip only one. |

These are deliberately unusual objects, but they identify concrete missing
preconditions for an unrestricted Python-to-Lean refinement. The checker
asserts each exact exception class/message or return value and binds the
unchanged source and checker hashes. It is a finite behavior audit, not a Lean
proof about Python objects. The typed Lean theorem remains valid for its
stated materialized ordinary-input domain.

The verifier reruns this source-bound audit and rejects stale source, checker,
decoder-loop, typed-bridge or typed-validation Lean hashes. The finite audits
supports its tested domain; the Lean theorems cover all materialized tagged
finite inputs and the resulting typed state spaces, source-order rows and
labelled-record mismatch counts. A full
source-to-Lean refinement proof for arbitrary Python inputs and an independent
software review remain open. These limits do not affect the separate Lean
proof of PUB02 Theorem 5.3.

[[PUB02 - Proof Package|PUB02 results]] · [[PUB02 - Damage correction proof|Uniform damage theorem]] · [[PUB02 - Supporting claims and evidence|Other supporting claims]]
