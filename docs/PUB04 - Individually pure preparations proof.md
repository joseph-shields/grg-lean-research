# PUB04 — individually pure preparations

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 4.2 — Individually pure preparations|Proposition 4.2]].
**Formal status:** Lean checked for the exact five-class response table stated in the manuscript, in `Continuance/SourcePairFiltering/PurePreparations.lean`. The separate identification of that table with projectors of the concrete 240-root graph remains an open supporting binding under Proposition 4.1.

## What “pure” means here

A class probability vector $p=(p_s)$ is required to have mean $F_0+\gamma F_l$ for **every** real spectral coefficient vector $F$, where the class response is $Y_s=\sum_m c_m(s)F_m$ and $l$ is one of the four nonconstant rows. Requiring the identity for every $F$ fixes the entire coefficient vector of the response. It is stronger than matching one measured response.

The source formula is

$$p_s=w_s\left(1+\frac{\gamma c_l(s)}{d_l}\right),\qquad w_s=\frac{n_s}{240}.$$

Lean checks the exact dual-column identity of the printed five-by-five table. It then recovers **any** class vector from its five response moments, so a vector with the required response must equal the displayed $p$. Conversely, substituting the displayed $p$ gives $F_0+\gamma F_l$ for every $F$. The five probabilities always sum to one; nonnegativity determines feasibility.

## Sharp nonnegative range

Each $w_s$ is strictly positive. The same-label class has $c_l(2)=d_l$, so its probability requires $1+\gamma\geq0$, or $\gamma\geq-1$. The most negative class coefficient gives the upper bound. Lean checks the minimum entry in each table row and proves that **all five** class probabilities are nonnegative exactly when

$$-1\leq\gamma\leq-\frac{d_l}{\min_s c_l(s)}.$$

| Level $l$ | $d_l$ | $\min_s c_l(s)$ | Exact feasible interval |
| --- | ---: | ---: | --- |
| 28 | 8 | −8 | $[-1,1]$ |
| 48 | 35 | −5 | $[-1,7]$ |
| 58 | 112 | −112 | $[-1,1]$ |
| 60 | 84 | −6 | $[-1,14]$ |

`individually_pure_preparations` combines uniqueness, response, normalization and the exact interval. This is a statement about finite class mixtures and the printed response table. It does not assert that a laboratory source can realize a chosen mixture, and it does not resolve Proposition 4.1's graph-projector table binding. The manuscript's broader two-preparation contrast problem is a later theorem.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
