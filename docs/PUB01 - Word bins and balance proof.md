# PUB01 — full-space word bins and balance

**Source:** the unnumbered word-bin equation and following sentence after Theorem 5, `PUB01/paper.tex`, lines 283–287. **Status:** Lean checked for all positive moduli and bases, all widths, and valid words $0\le w<\beta^k$.

## Claim in plain language

Let $q>0$, $\beta>0$, and $M=\beta^k$. A canonical state is an integer $0\le r<q$. It prints word $w$ when $\lfloor Mr/q\rfloor=w$. For every valid word $0\le w<M$, the number of states printing it is

$$C_k(w)=\left\lceil\frac{(w+1)q}{M}\right\rceil-\left\lceil\frac{wq}{M}\right\rceil.$$

Each count is either $\lfloor q/M\rfloor$ or $\lfloor q/M\rfloor+1$. Thus any two full-space word counts differ by at most one. The claim includes empty bins when $M>q$.

## Why the formula holds

The quotient equals $w$ exactly when $wq\le Mr<(w+1)q$. Since $M>0$, the integer states are precisely

$$\left\lceil\frac{wq}{M}\right\rceil\le r<\left\lceil\frac{(w+1)q}{M}\right\rceil.$$

The valid-word condition puts the upper endpoint at or below $q$, so this interval already lies in the canonical state space. Counting its integers gives the ceiling difference. Write $q=aM+s$ with $0\le s<M$. Then the count is $a$ plus the change between $\lceil ws/M\rceil$ and $\lceil(w+1)s/M\rceil$. That change is either zero or one because the numerator grows by $s<M$.

## Exact Lean correspondence

| Source step | Checked declaration |
| --- | --- |
| Full canonical-state bin | `wordBinStates` |
| Half-open integer interval | `word_bin_states_eq_interval` |
| Printed ceiling-difference equation | `word_bin_count_formula` |
| Count is floor or ceiling of the average | `word_bin_count_floor_or_ceil` |
| Pairwise counts differ by at most one | `word_bin_counts_differ_at_most_one` |

**Code:** `Continuance/NumberOcean/WordBinCount.lean`. This counts all $q$ canonical states. Counts along a chosen orbit require intersecting each bin with that orbit; no orbit-balance claim follows from this proof. The source's $q,\beta\ge2$ assumptions imply the positive assumptions used in Lean. Independent mathematical review remains open.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Word resolution and joint recovery proof|Theorem 5 proof]] · [[00 - Proof Packages|All proof packages]]
