# PUB02 — decoder outcome contract

**Scope:** The mathematical three-outcome decoder is Lean checked for every
finite admitted state space. The unchanged Python implementation is compared
with an independent oracle over an explicit finite domain. Python semantics
on arbitrary inputs are not formalized in Lean.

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

The finite classifier is a mathematical Lean specification. It uses a finite
set and does not claim to execute the Python loop or prove Python runtime
semantics. It also has no claim about performance.

## Source implementation check

`sources/PUB02/code/recovery.py` lines 190–223 validate $q$, $\kappa$,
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
noncanonical integer readings and the cap below, at and above $q^2$.
The exact source hash, domain and outcome counts are in
`verification/pub02-decoder-audit.json`.

The finite audit is strong evidence for the source's tested domain, while
the Lean contract proves the abstract classifier for all finite state spaces.
A full source-to-Lean refinement proof for arbitrary Python inputs remains
open, as do the source `row`/fast-doubling implementation proof and an
independent software review. These limits do not affect the separate Lean
proof of PUB02 Theorem 5.3.

[[PUB02 - Proof Package|PUB02 results]] · [[PUB02 - Damage correction proof|Uniform damage theorem]] · [[PUB02 - Supporting claims and evidence|Other supporting claims]]
