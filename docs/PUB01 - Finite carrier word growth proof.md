# PUB01 — finite-carrier word growth

**Source:** frozen `paper.tex`, line 356, after Corollary 7. **Status:** the actual attained-word count bound and its zero logarithmic limsup are Lean checked. Corollary 7 itself has a separate [[PUB01 - Projected block graph proof|numbered proof]].

## Count actual words

Fix a finite set $S$ of canonical remainder states. For each width $k$, the source's $N_k$ counts distinct words **attained from states in $S$**:

$$N_k=|\{W_k(r):r\in S\}|.$$

`attainedWords` is exactly the image of the finite carrier under the already checked `wordValue` map. `mem_attainedWords_iff` proves the membership characterization in both directions. The image cannot contain more elements than its source:

$$N_k\le |S|\qquad\text{for every }k.$$

This is `attained_words_card_le`. It needs only finiteness; the source's forward-invariance assumption is needed for Corollary 7, but not for this counting inequality.

## Zero asymptotic growth

For the logarithmic expression, assume $S$ is nonempty. Then every width has at least one attained word, so $N_k>0$ (`attained_words_card_pos`). The count bound gives

$$0\le\log N_k\le\log|S|.$$

Dividing by $k$ and letting $k\to\infty$ gives an actual limit of zero (`finite_word_growth_tendsto_zero`), hence the printed statement

$$\limsup_{k\to\infty}\frac{\log N_k}{k}=0$$

(`finite_word_growth_limsup_zero`). The Lean sequence is defined at $k=0$ by real division's totalized convention; this has no effect on its limit at infinity.

## Graph paths are a different count

The argument counts words of genuine states. A projected graph can assemble edges from incompatible hidden-state histories, so its path language can be larger. The separately checked modulo-1553 example gives a zero-to-zero one-digit edge but no actual nonzero-state four-digit word `0000` (`mod1553_one_digit_zero_self_edge`, `mod1553_four_digit_zero_absent`). Thus a growth rate calculated from unrestricted graph paths cannot be substituted for $N_k$ without a history-lifting proof. This is a scope warning, not a claim that the particular modulo-1553 graph has positive entropy.

| Source clause | Checked Lean declaration |
| --- | --- |
| Attained words are precisely words of states in $S$ | `mem_attainedWords_iff` |
| Every width has $N_k\le\#S$ | `attained_words_card_le` |
| Nonempty carrier gives $N_k>0$ | `attained_words_card_pos` |
| Limit and limsup of $k^{-1}\log N_k$ are zero | `finite_word_growth_tendsto_zero`; `finite_word_growth_limsup_zero` |
| Exact graph-path cautionary example | `mod1553_one_digit_zero_self_edge`; `mod1553_four_digit_zero_absent` |

**Code:** `Continuance/NumberOcean/FiniteWordGrowth.lean`, with the graph example in `Mod1553Language.lean`. The proof uses finite image cardinality and a bounded-sequence limit, with no simulation. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
