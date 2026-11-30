# PUB04 — fixed-marginal filter without a constant diagonal

**Source:** current working PUB04 paper, lines 134–135. **Status:** Lean checked as `PUB04/GENERAL-PROJECTOR-FILTER`.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Balanced fixed-marginal sector filter proof|Constant-diagonal theorem]] · [[00 - Coverage and open gates|Coverage and remaining gates]]

## Statement and hypotheses

Let $P$ be a real symmetric projector on $N>0$ labels. Assume $P\mathbf1=0$. Let $m>0$ bound every diagonal entry of $P$; the source takes $m=m_P$, the maximum diagonal. For $0\leq\varepsilon\leq1/(Nm)$, set

$$
\Pi^\pm_{ij}=N^{-2}\pm\frac{\varepsilon}{N}P_{ij}.
$$

Lean proves that both arrays are nonnegative probability distributions, each source label has uniform marginal $1/N$, and their total probability is one. For a kernel $K=\sum_sF_sP_s$ built from pairwise orthogonal symmetric projectors, the difference of normalized mean responses is

$$
\overline Y_+-\overline Y_-=2\varepsilon\operatorname{tr}(P)F_P.
$$

The result removes the equal-diagonal hypothesis from the source's existence construction. It does not claim that a physical source actuator can prepare either distribution.

## Why the bound is enough

A symmetric idempotent matrix is positive semidefinite: $P=P^\mathsf{T}P$. Applying its quadratic-form inequality to $e_i+e_j$ and $e_i-e_j$ gives

$$
|P_{ij}|\leq\frac{P_{ii}+P_{jj}}2\leq m.
$$

The permitted $\varepsilon$ therefore satisfies $\varepsilon|P_{ij}|/N\leq N^{-2}$, so neither sign can make an entry negative. The identity $P\mathbf1=0$ says every row sum is zero; symmetry gives the column sums. The uniform term then contributes exactly $1/N$ to each marginal.

The two preparations differ by $2\varepsilon P/N$. With the paper's response normalization $Y_{ij}=NK_{ij}$, their mean difference is $2\varepsilon\sum_{ij}P_{ij}K_{ij}$. Pairwise projector orthogonality makes this pairing $\operatorname{tr}(P)F_P$.

## Formal and source links

`Continuance/SourcePairFiltering/GeneralProjectorFilter.lean` checks the entry bound, probability properties, zero-sum bridge, mean difference and spectral coefficient. The source-bound registry entry lists the exact declarations. The printed graph with its constant diagonal remains covered by [[PUB04 - Balanced fixed-marginal sector filter proof|Theorem 3.1]]; this page checks the separate unnumbered generalization.
