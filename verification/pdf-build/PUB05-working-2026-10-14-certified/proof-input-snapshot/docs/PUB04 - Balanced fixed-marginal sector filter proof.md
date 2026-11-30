# PUB04 — balanced fixed-marginal sector filter

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 3.1 — Balanced fixed-marginal sector filter|Theorem 3.1]].
**Formal status:** Lean checked in `Continuance/SourcePairFiltering/BalancedFilter.lean` for any finite nonempty label set and finite family of real symmetric orthogonal projectors satisfying the stated constant-sector and selected-sector conditions. This is a mathematical preparation and response theorem; it does not assert that a physical source actuator exists.

## Preparation and its assumptions

Write $N$ for the number of labels. The constant projector has entries $(P_0)_{ij}=1/N$. Choose a different spectral sector $l$ whose projector is symmetric and has constant diagonal $c>0$. Orthogonality to $P_0$ forces every row sum of $P_l$ to vanish; symmetry gives zero column sums. Since $d_l=\operatorname{tr}P_l=Nc$, Lean checks that its definitions are exactly the paper's

$$\Pi^{l,\pm}_{ij}=\frac1{N^2}\pm\frac{(P_l)_{ij}}{Nd_l}.$$

The full spectral family is assumed orthogonal. A separate completeness assumption $\sum_lP_l=I$ is unnecessary for this theorem: the response kernel is explicitly $K=\sum_lF_lP_l$, and the proof only uses orthogonality and the constant sector.

## Why these are probability distributions

A symmetric idempotent real matrix is positive semidefinite: $P_l=P_l^{\mathsf T}P_l$. Applying positivity to the vectors $e_i+e_j$ and $e_i-e_j$ gives $|(P_l)_{ij}|\leq c$. Hence $c\pm(P_l)_{ij}\geq0$, so every preparation entry is nonnegative. Summing over either label cancels the projector term and leaves the uniform marginal $1/N$. Summing a marginal over all $N$ labels gives total mass one. Lean checks each conclusion separately and together in `balanced_fixed_marginal_sector_filter`.

## Why the response selects one sector

The paper defines $Y_{ij}=NK_{ij}$ and $\overline Y=\sum_{ij}\Pi_{ij}Y_{ij}$. For $K=\sum_sF_sP_s$, the uniform term contributes $F_0$: the $P_0$ row sum is one and every other projector has zero row sum. Symmetry and $P_lP_s=\delta_{ls}P_l$ give

$$\sum_{ij}(P_l)_{ij}K_{ij}=\operatorname{tr}(P_lK)=d_lF_l.$$

After the factor $N$ in $Y$, the projector contribution is $\pm F_l$. Lean therefore checks $\overline Y_{l,\pm}=F_0\pm F_l$ and $(\overline Y_{l,+}-\overline Y_{l,-})/2=F_l$ for every real coefficient vector $F$.

## Sharp coefficient within the stated family

Replace the projector term by $\pm b(P_l)_{ij}/(Nd_l)$. The minus preparation has diagonal entry $(1-b)/N^2$, so nonnegativity forces $b\leq1$. The previous entry bound establishes feasibility at $b=1$ for both signs. This proves that one is the largest feasible nonnegative coefficient within the symmetric family. It does not claim optimality among every conceivable preparation; the manuscript treats that wider design question separately.

The source theorem's finite graph calculations remain supporting instances, while the Lean proof is general under the displayed projector hypotheses. Independent specialist review and experimental realization remain open.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
