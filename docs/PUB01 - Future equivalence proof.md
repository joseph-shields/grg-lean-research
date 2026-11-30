# PUB01 — future equivalence proof

**Manuscript result:** Theorem 6, *Coarsest future-sufficient state*.

## Model

A state belongs to a set $X$. Each admitted action $a$ has a total,
deterministic update $U_a:X\to X$. Each observer $j$ has a specified
readout $O_j$. A finite action list is executed from left to right.
The empty list leaves the state unchanged.

Two states are **future equivalent** when every specified observer gives the
same reading after every admitted finite action list:

$$x\sim y\quad\Longleftrightarrow\quad
O_j(U_wx)=O_j(U_wy)\quad\text{for every }j,w.$$

Agreement of present readings alone is insufficient.

## Why equivalence classes form an exact state description

1. **Equivalence relation.** Equality of readings is reflexive, symmetric and
   transitive. Requiring those equalities for every $j,w$ preserves all three properties.
2. **Readouts descend.** The empty action list is included. Equivalent states
   therefore have the same present readouts.
3. **Updates descend.** Suppose $x\sim y$. Any future list after action $a$
   is the list consisting of $a$ followed by that future list. Its readouts
   agree by the original equivalence. Hence $U_ax\sim U_ay$.

The class update $[x]\mapsto[U_ax]$ and class readout $[x]\mapsto O_j(x)$
therefore do not depend on the representative chosen. Repeated application
shows that the quotient preserves every finite future reading.

## Why this partition is the coarsest exact one

Let another encoding $E:X\to Y$ preserve the same updates and readouts.
Preservation means that encoded updates commute with $E$, and that each
original reading can be recovered from the encoded state.

Induction on the action list shows that $E$ commutes with every finite future.
If $E(x)=E(y)$, the encoded future readings agree. The original future
readings must then agree too, so $x\sim y$.

Thus any exact encoding can identify only states already identified by this
quotient. This is the stated coarseness property.

## Formal correspondence

File: `Continuance/NumberOcean/FutureState.lean`.

| Proof step | Lean declaration |
| --- | --- |
| Ordered finite action lists | `run` |
| Definition of future equivalence | `FutureEquivalent` |
| Equivalence relation | `futureSetoid` |
| Stability under one action | `future_equivalence_preserved_by_update` |
| Well-defined class update and readout | `quotientUpdate`, `quotientRead` |
| Encoding preserves update and readout | `quotient_preserves_update`, `quotient_preserves_readout` |
| Class equality is exactly future equivalence | `quotient_equality_iff_future_equivalence` |
| Exact encodings preserve action lists | `encoding_preserves_sequences` |
| Coarseness | `exact_encoding_implies_future_equivalence` |

The types of states, actions, observers and readings are arbitrary. No
finiteness assumption is needed for this theorem. The finite refinement
algorithm discussed after the theorem requires separate formal coverage.

[[PUB01 - Proof Package|Return to PUB01]] · [[Proof standard|Proof and evidence labels]]
