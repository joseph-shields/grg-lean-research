# PUB02 — labelled schedule sorting and replay

**Source:** Theorem 2.2 proof, `sources/PUB02/source/paper.tex` line 153, requires consistency in every recorded coordinate. The supplied `recover_exact` routine in `sources/PUB02/code/recovery.py` validates time/value lengths, sorts zipped `(time, value)` pairs at line 114, and replays the candidate against the original time order at lines 125–127.

## Why the labels matter

An observation is a pair $(t,y_t)$: the update count and the value seen at that count. Sorting whole pairs changes only their order. It does not change which value belongs to which time. For the modulo-30 example, input times $(8,0,3)$ with values $(22,7,29)$ sort to $(0,7),(3,29),(8,22)$; the candidate still has to replay as $(22,7,29)$ in the caller's order.

Lean defines `readingAt` from the actual recurrence update and `fitsLabelledRecord` as equality at every supplied labelled pair. `fits_labelled_record_perm` proves any permutation of complete pairs preserves fitting, and `fits_labelled_record_mergeSort` specializes this to sorting by time. For equal-length inputs, `fits_labelled_record_zip_iff` proves fitting the zipped pairs is equivalent to the original-order reading list equalling the supplied values. `sorted_labelled_record_iff_original_replay` joins those two facts directly.

`replay_eq_at_member` extracts equality at every listed time from equal replay lists. `replay_injective_of_schedule_injective` then transports the paper's checked scheduled-record injection to a caller-order time list containing the same first acquisition and every lagged acquisition. Under that explicit coverage condition, `replay_candidate_unique` says two states replaying to one received list are equal. Sorting therefore cannot create or erase a fitting state, and the final replay enforces every supplied coordinate.

| Step | Lean declaration |
| --- | --- |
| Exact reading at a time | `readingAt` |
| Labelled-pair fitting | `fitsLabelledRecord` |
| Any pair permutation | `fits_labelled_record_perm` |
| Sorting complete pairs | `fits_labelled_record_mergeSort` |
| Zipped inputs and original-order replay | `fits_labelled_record_zip_iff`, `sorted_labelled_record_iff_original_replay` |
| Unique replaying state under injectivity | `replay_candidate_unique` |
| Checked schedule injection in caller order | `replay_eq_at_member`, `replay_injective_of_schedule_injective` |

The formal file is `Continuance/ScheduledRecovery/RecordOrder.lean`. It accepts any commutative ring and any time list for the order facts, including the source's distinct nonnegative times. The injection bridge assumes the caller list contains the canonical first time and lags; the Python sorter is intended to create exactly that representation, but its full runtime semantics are not formalized here. Python input validation, the concrete `bezout` routine and exception control flow still need their own implementation review.

[[PUB02 - Scheduled recovery proof|Gcd and inverse proof]] · [[PUB02 - Supporting claims and evidence|Paper-level evidence]] · [[PUB02 - Proof Package|PUB02 package]]
