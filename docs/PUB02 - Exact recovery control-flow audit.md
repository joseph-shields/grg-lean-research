# PUB02 — `recover_exact` control-flow audit

**Evidence type:** source-order inspection plus a bounded, independent source-code outcome check. Frozen paper: `sources/PUB02/source/paper.tex`, reference-algorithm paragraph at line 396. Supplied implementation: `sources/PUB02/code/recovery.py`, lines 22–44 and 106–128. The frozen files are unchanged.

## Branches in source order

| Source step | Input or condition | Outcome and precedence |
| --- | --- | --- |
| `parameters`, lines 37–39 and 109 | $q$ must be an `int` other than `bool` and at least 2; then $\kappa$ must be an `int` other than `bool` and at least 1 | The first invalid parameter raises `ValueError` before time inspection. |
| `validated_times`, lines 27–35 and 110 | Convert the time sequence to a tuple; require nonempty, nonnegative integer non-Boolean entries, then distinctness | Empty, invalid time, or duplicate errors occur before value-count and reading checks. |
| Length comparison, lines 111–112 | One value per time | A mismatch raises `ValueError` before checking any reading type. |
| `residue`, lines 41–44 and 113 | Each reading must be an integer other than `bool` | `ValueError` on the first bad reading; valid negative or large integers are reduced modulo $q$. |
| Pair sorting and lag construction, lines 114–120 | Sort complete $(t,y)$ pairs, then compute modular lag rows and residuals | These operations run only after the above validation. |
| Bézout gcd branch, lines 121–123 | $g=\gcd(q,A_{h_1},\ldots)$ | If $g\ne1$, `AmbiguousRecord` is raised **before** consistency is decided, including for an unattainable word. |
| Candidate and full replay, lines 124–128 | Recover the earliest second coordinate, shift backward, and encode all original-order readings | Equality returns the canonical state; inequality raises `InconsistentRecord`. |

`AmbiguousRecord` and `InconsistentRecord` are `RecoveryError` subclasses, and `RecoveryError` is a `ValueError` subclass. The source's ambiguity message explicitly says consistency was not decided. The Lean [[PUB02 - Validated exact recovery wrapper proof|wrapper proof]] covers the mathematical gcd-one reconstruction and replay split after validation; the [[PUB02 - Labelled schedule and replay proof|labelled proof]] covers sort and caller-order equivalence. Neither is a formal Python interpreter or a proof of the exact source exception order above.

## Independent bounded check

Run `python3 tools/check_pub02_recover_exact.py`. The checker imports only the supplied `recover_exact` as the code under test. Its oracle directly iterates $(a,f)\mapsto(f,a+\kappa f)\bmod q$, enumerates **all $q^2$ states** for each setting, groups complete reading words into fibres, and compares the returned state or exact exception class. It does not call the supplied `encode`, `row`, `sequence_pair`, `fibre_count`, `bezout` or `backward` to compute expectations.

The declared domain is $q=2,\ldots,9$, $\kappa\in\{1,2,3\}$ and ten nonempty distinct schedules, including unsorted and one-reading schedules: **240 schedule settings**. Across their sampled attained words, unattained words and residue-shifted inputs, **2,140 outcomes passed**: 1,272 unique returns, 601 ambiguity exceptions and 267 inconsistency exceptions. **Eleven** fixed controls checked parameter, time, length and reading validation order and exact message text. The receipt is `verification/computations/PUB02-recover-exact-outcomes.json`, with frozen-source, implementation, Lean and checker hashes.

This is finite evidence for the stated domain. It does not establish behavior for arbitrary Python objects or unbounded integers, schedules and word lengths. The next formal software gate is an explicit input and branch contract covering source validation and exception order; independent software review and native Obsidian visual inspection remain open.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]] · [[PUB02 - Validated exact recovery wrapper proof|Mathematical wrapper]]
