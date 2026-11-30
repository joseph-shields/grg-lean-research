# PUB01 — finite word-history lift

**Source:** the unnumbered recurrence `eq:lift` and the realization claim in `PUB01/paper.tex`, lines 313–322. **Status:** the exact recurrence, compatible-chain equivalence and invariant-set scope are Lean checked.

## The test in plain language

Let $S$ be a set of canonical remainder states. A width-$k$ block prints $W_k(r)$ and moves the state to $T^k(r)$. Assume $T^k(S)\subseteq S$, as in the paper. For requested blocks $w_0,\ldots,w_n$, keep only states in $S$ printing $w_0$. Then repeatedly move **each surviving state** through the actual $k$-step update and retain the successors printing the next requested block:

$$S_0=\{r\in S:W_k(r)=w_0\},\qquad
S_{j+1}=\{T^k(r):r\in S_j,\ W_k(T^k(r))=w_{j+1}\}.$$

Lean's `wordHistoryCandidates` implements exactly this image-then-filter recurrence. It never chooses a new hidden state merely because that state prints the same visible block.

## Why nonempty means realizable

`compatibleWordTail` describes one starting state and its successive updates, checking each requested block along that single chain. Lean proves a stronger endpoint statement: a state lies in the final candidate set **if and only if** it is the endpoint of such a chain starting in $S$ and printing the entire request. Taking an existential over endpoints gives the source result: the proposed history is realizable exactly when the final set is nonempty.

The invariant-set premise is checked separately. It keeps every candidate and every intermediate state in $S$. The Lean equivalence also works without invariance if one only asks whether the deterministic update chain matches the words; the source's within-$S$ interpretation uses the explicit invariant premise.

## The paper’s zero-word example

For the nonzero states modulo 1553, Lean proves the set is invariant under multiplication by ten. The request `000` has a surviving chain starting at state 1 and ending at state 100. The request `0000` leaves the candidate set empty. This is the precise lift test behind the [[PUB01 - Modulo 1553 orbit and language proof|local graph counterexample]]: the graph has a $0\to0$ edge, but it cannot reuse that edge while silently changing the hidden state.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| Initial set $S_0$ and step $S_{j+1}$ | `wordHistoryCandidates`; `word_history_initial_candidates`; `word_history_next_candidates` |
| Actual width-$k$ successor and word | `wordHistoryStep`; previously checked `word_successor_is_iterate` |
| One full predecessor chain for each survivor | `compatibleWordTail`; `word_history_candidates_mem_iff` |
| Nonempty exactly when realizable | `wordHistoryRealizable`; `word_history_nonempty_iff_realizable`; `word_history_lift_exact` |
| Invariant carrier and within-$S$ histories | `wordHistoryInvariant`; `word_history_candidates_subset_allowed`; `compatible_word_tail_finish_allowed` |
| Modulo-1553 `000` survives and `0000` fails | `mod1553_nonzero_states_invariant`; `mod1553_three_zero_lift_nonempty`; `mod1553_four_zero_lift_empty` |

**Code:** `Continuance/NumberOcean/WordHistoryLift.lean`. A requested history is nonempty, as in the source's $w_0,\ldots,w_n$ notation. The implementation assigns the empty request its initial set $S$ only as a convenient fold base. The result is exact finite-state logic; it is not an empirical test or an independent review.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Modulo 1553 orbit and language proof|Modulo-1553 example]] · [[00 - Proof Packages|All proof packages]]
