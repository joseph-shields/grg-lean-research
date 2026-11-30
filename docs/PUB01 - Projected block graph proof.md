# PUB01 — projected block graph proof

**Result:** Corollary 7, “Determinism of the projected block graph”. **Status:** Lean checked.

## Claim in plain language

Take a collection $S$ of canonical remainders that stays inside itself after every $k$-digit update. Draw an edge from each state's current word $W_k(r)$ to the word printed after its update, $W_k(T^k r)$. The word graph is deterministic exactly when different states in $S$ always print different current words.

Here **deterministic** means that two states in $S$ with the same current word must have the same next word. It does not mean that every path through the graph comes from one state orbit. That separate history-lifting issue is discussed in the manuscript.

## Proof

If $W_k$ is injective on $S$, a current word fixes its state and therefore its successor word.

For the converse, start with two states in $S$ sharing a word. Graph determinism makes their next words equal. Invariance keeps both successors in $S$, so the same argument applies again. Lean proves equality of their words at every whole-block step.

The checked quotient-composition law combines those equal blocks into equal longer words. Because $\beta>1$ and $k>0$, some finite number of blocks has multiplier $(\beta^k)^m\ge q$; Lean chooses the exact natural ceiling logarithm $m=\operatorname{clog}_{\beta^k}q$. Theorem 5 proves that a word at this length identifies the initial state. The two original states are therefore equal.

## Exact Lean correspondence

| Source ingredient | Checked declaration |
| --- | --- |
| $S$ is invariant under the whole-block successor | `BlockInvariant` |
| Every current word fixes one successor word | `BlockGraphDeterministic` |
| Equal words continue along both actual orbits | `block_graph_future_words_equal` |
| Equal successive blocks give equal longer quotient words | `higher_word_of_equal_future_blocks` |
| Determinism iff $W_k$ is injective on $S$ | `block_graph_deterministic_iff_injective` |

**Scope:** The source's $X_q=\{0,\ldots,q-1\}$ is represented by `Fin q`, so every state set is finite. The theorem assumes $\beta>1$, a positive block width and forward invariance under `wordSuccessor`, which `word_successor_is_iterate` identifies with $T^k$. These are the intended source conditions. The theorem uses the exact arithmetic word map and Theorem 5's proved injectivity threshold, not a simulation or an assumed future-separation axiom.

**Code:** `Continuance/NumberOcean/BlockGraph.lean`.  
**Source:** preserved original review snapshot `PUB01/paper.tex`, Corollary 7 and proof, lines 350–355. Independent review and the source's separate language-count example remain open.

[[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All proof packages]]
