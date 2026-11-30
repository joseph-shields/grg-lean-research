# PUB04 — largest cancelling contrast

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 5.1 — Largest cancelling contrast|Theorem 5.1]].
**Formal status:** Lean checked for the manuscript's exact five-class response table in `Continuance/SourcePairFiltering/SharpContrast.lean`. The uniform-marginal lift uses the source's regular relation-count hypotheses; the separate proof that the concrete 240-root graph has those counts remains open under Proposition 4.1.

## Why the contrast has a sharp limit

Let $Y_s=\sum_m c_m(s)F_m$. Two nonnegative normalized class laws $p^+$ and $p^-$ must satisfy

$$\sum_s(p_s^+-p_s^-)Y_s=D_lF_l\quad\text{for every real coefficient vector }F,\qquad D_l>0.$$

The exact five-class inverse fixes the entire signed difference, not just its value on one response:

$$p_s^+-p_s^-=D_la_l(s),\qquad a_l(s)=\frac{w_sc_l(s)}{d_l}.$$

For any two probability vectors, $\sum_s|p_s^+-p_s^-|\leq\sum_s(p_s^++p_s^-)=2$. Since $D_l>0$, substitution gives

$$D_l\leq D_l^{\max}=\frac{2}{\sum_s|a_l(s)|}.$$

Lean checks that each nonconstant inverse row has strictly positive $\ell^1$ norm, so the division is valid. Exact table arithmetic gives $D_l^{\max}=240/29,\ 40/3,\ 80,\ 30$ for levels $28,48,58,60$ respectively. This is a contrast bound, not a precision or variance guarantee.

## The attaining preparations and uniqueness

Write $A_l=\tfrac12\sum_s|a_l(s)|$. The exact table has zero row sum for nonconstant $a_l$, so its positive and negative parts each have mass $A_l>0$. Define

$$p_s^+=\frac{\max(a_l(s),0)}{A_l},\qquad
p_s^-=\frac{\max(-a_l(s),0)}{A_l}.$$

Lean checks that each vector is nonnegative and normalized, their supports are disjoint, and their response difference is $D_l^{\max}F_l$ for every real $F$. At equality, any other nonnegative normalized pair must have the same signed class difference. Each of its plus entries is at least the corresponding extremal plus entry; since both plus vectors sum to one, they agree entrywise, and then the minus vectors agree too. The uniqueness claim concerns class totals, not how probability is distributed among pairs within one class.

## Joint-label preparations

For any joint-label law, Lean groups its pair probabilities into five relation totals. Nonnegative entries and unit total mass make those totals a class probability vector. A readout constant within each relation has exactly the same mean after grouping, so the sharp bound applies even when the law is not uniform within a class.

Conversely, under the manuscript's row and column population conditions, `root_extremal_uniform_marginal_lifts` applies the class preparation formula $\Pi_{ij}=p_{s(i,j)}/(Nn_{s(i,j)})$ to both extremal class laws. The resulting joint laws are nonnegative, normalized and have both marginals $1/N$. This is a conditional mathematical lift. The accepted Lean library has not yet certified those population conditions for the concrete 240-root graph, and no physical source actuator is claimed.

`largest_cancelling_contrast` combines the sharp bound, equality uniqueness, attaining pair and disjoint support. `root_arbitrary_joint_contrast_upper_bound` and `root_extremal_uniform_marginal_lifts` check the two joint-law clauses.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
