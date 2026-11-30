# PUB01 — finite refinement reaches the exact future classes

**Source:** the unnumbered paragraph immediately after Theorem 6, `PUB01/paper.tex`, line 312. **Status:** the class-count bound and stable-partition identity are Lean checked.

## What the rounds do

Start by grouping states that have the same present value for **every specified readout**. Call this partition $P_0$, and let $C$ be its number of nonempty classes. Given $P_n$, keep two states together at the next round exactly when they are together in $P_n$ **and** their successors under every admitted action are together in $P_n$. The conjunction means a round can split classes but cannot merge them.

This is a simultaneous version of the paper’s instruction to split whenever successors fall into different classes. It defines one mathematical refinement round even when several classes split at once.

## Why the bound is exactly the printed one

A strict round separates a pair that was together before. Mapping each new class back to its old class is surjective and, for that pair, not injective. Lean therefore proves that the new quotient has **strictly more classes**. Any partition of $X$ has at most $|X|$ nonempty classes. Starting at $C$, there cannot be more than $|X|-C$ strict rounds before a stable round is reached. In particular, Lean gives some $n\leq |X|-C$ with $P_{n+1}=P_n$.

The argument uses only finiteness of the state set. It does not require a finite action or observer type to state the mathematical partition. To execute the splitting test as a program, the admitted actions, specified readouts and their equality tests must be effectively available; this module is the abstract correctness and termination proof, not such an enumerator.

## Why the stable classes are future classes

If $P_{n+1}=P_n$, any pair together in $P_n$ stays together after each action. Induction on a finite action word keeps the resulting pair in $P_n$. Since every $P_n$ refines present-readout agreement, the two states have the same readout after **every** word, including the empty word.

Conversely, states whose readouts agree after every action word start in the same present class. Induction on the round shows their successors remain paired, so no refinement round can split them. These two directions prove that the stable partition equals the future-equivalence relation in Theorem 6.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| Present-readout classes and one simultaneous split | `presentSetoid`; `refineSetoid`; `refinement` |
| A strict split increases the class count | `strict_round_increases_classes` |
| At most $\lvert X\rvert-C$ strict rounds until stability | `finite_refinement_stabilizes_within_bound` |
| Stable classes agree after every word, and vice versa | `stable_refinement_iff_future_equivalence`; `finite_refinement_recovers_future` |

**Code:** `Continuance/NumberOcean/PartitionRefinement.lean`. The quotient class count is mathematical and uses classical decidability internally. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Future equivalence proof|Theorem 6 proof]] · [[PUB01 - Encoding descent proof|Encoding descent]] · [[00 - Proof Packages|All proof packages]]
