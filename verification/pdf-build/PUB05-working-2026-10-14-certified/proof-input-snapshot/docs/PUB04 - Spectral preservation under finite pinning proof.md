# PUB04 — spectral preservation under finite pinning

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 6.1 — Spectral preservation under finite pinning|Proposition 6.1]].
**Formal status:** Partial. `Continuance/SourcePairFiltering/FinitePinning.lean` checks the finite matrix identities below under explicit hypotheses. The graph-specific positivity, class-algebra expansion and strict nonconstant spectral bounds remain open.

## The resolvent and its normalization

Let $P_s$ be a complete set of mutually orthogonal projectors. If each shifted level $\lambda_s+a$ is nonzero, Lean proves that

$$G_a=\sum_s\frac{P_s}{\lambda_s+a}$$

is a two-sided inverse of $\sum_s(\lambda_s+a)P_s$. Squaring gives $G_a^2=\sum_s P_s/(\lambda_s+a)^2$. If $(P_s)_{ii}=d_s/N$ for every label $i$, its diagonal is the same at every label and equals

$$D_a=(G_a^2)_{ii}=\frac1N\sum_s\frac{d_s}{(\lambda_s+a)^2}.$$

These are `spectral_resolvent_two_sided_inverse`, `spectral_resolvent_square`, and `spectral_resolvent_square_diagonal`. The concrete identification of this shifted operator with the specified 240-root graph Laplacian is still required.

## The pinning probability matrix

Define $Q_{ij}=G_{ij}^2/D$. `pinning_profile_source_formula` checks this entry formula. `pinning_profile_probability_properties` shows that $Q$ is symmetric, strictly positive entrywise, and has every row and column sum one, provided $G$ is symmetric and strictly positive entrywise, $D>0$, and $(G^2)_{ii}=D$ everywhere. The row identity follows from symmetry: $\sum_jG_{ij}^2=(G^2)_{ii}$.

`pinning_profile_posDef` uses the Schur product theorem: if $G$ is positive definite and $D>0$, then $Q$ is positive definite. `pinning_profile_relation_constant` shows that a resolvent constant on relation classes gives a profile constant on those classes, with value $g(s)^2/D$. This does not yet identify the five-dimensional graph class algebra or its projector expansion.

## What the filter preserves

For an established expansion $Q_a=\sum_s h_s(a)P_s$, `spectral_kernel_product` and `spectral_kernel_sandwich` prove

$$Q_a\Bigl(\sum_s f_s(R)P_s\Bigr)Q_b
=\sum_s h_s(a)f_s(R)h_s(b)P_s.$$

Thus any fixed filter that extracts sector $l$ returns $h_l(a)f_l(R)h_l(b)$. `fixed_profile_preserves_any_sector_filter` checks this for every coefficient vector. Once a stochastic profile has the claimed spectral expansion and $P_0$ is the constant projector, `pinning_zero_sector_factor_one` proves $h_0=1$.

The remaining Lean obligations are to prove the specified graph's resolvent is strictly positive entrywise for every finite $a>0$; bind its relation-constant values and projectors to the exact root graph; prove the expansion exists; and prove $0<h_s(a)<1$ for every nonconstant sector. These conditions are not treated as checked results. Positive-mass, maintenance and backreaction requirements for a physical source remain separate.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
