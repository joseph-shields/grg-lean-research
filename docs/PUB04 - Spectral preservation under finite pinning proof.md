# PUB04 — spectral preservation under finite pinning

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 6.1 — Spectral preservation under finite pinning|Proposition 6.1]].
**Formal status:** Lean-checked for the named Proposition 6.1 on the supplied 240-root graph. `RootPinningConcrete.lean` discharges the graph premises of the finite matrix lemmas and proves the concrete profile, five-sector expansion and strict factors for every positive finite pinning depth. Independent specialist mathematical review remains open.

## The resolvent and its normalization

Let $P_s$ be a complete set of mutually orthogonal projectors. If each shifted level $\lambda_s+a$ is nonzero, Lean proves that

$$G_a=\sum_s\frac{P_s}{\lambda_s+a}$$

is a two-sided inverse of $\sum_s(\lambda_s+a)P_s$. Squaring gives $G_a^2=\sum_s P_s/(\lambda_s+a)^2$. If $(P_s)_{ii}=d_s/N$ for every label $i$, its diagonal is the same at every label and equals

$$D_a=(G_a^2)_{ii}=\frac1N\sum_s\frac{d_s}{(\lambda_s+a)^2}.$$

These are `spectral_resolvent_two_sided_inverse`, `spectral_resolvent_square`, and `spectral_resolvent_square_diagonal`. `root_laplacian_projector_expansion` identifies the actual graph Laplacian with the five checked projector levels. `root_spectral_resolvent_inverse` applies the finite spectral inverse to this operator for every $a>0$.

For a finite graph with nonnegative adjacency weights, common row sum $d$, positive shift $a$, and a verified inverse $G=((d+a)I-A)^{-1}$, `shifted_graph_resolvent_nonnegative` proves every entry of $G$ is nonnegative. Its maximum-principle proof takes a minimum of one inverse column: a negative minimum would make the shifted Laplacian equation negative where its unit source is nonnegative. If positive adjacency paths connect every pair of vertices, `shifted_graph_resolvent_positive` propagates positivity from the source vertex along each path. `spectral_graph_resolvent_positive` applies this argument to the displayed finite spectral resolvent. `root_spectral_resolvent_entry_positive` discharges all these premises for the actual 240-root graph.

For the supplied roots, `RootConnectivity.lean` contains a CSV-derived parent and distance for each vertex. Lean checks that each nonzero vertex's parent has a positive adjacency entry and smaller distance. `root_reachable_from_zero` assembles those checked steps into paths from root zero; `root_graph_connected` reverses paths using adjacency symmetry to connect every ordered pair. `RootClassRegularity.lean` now checks all five relation counts at every root and hence the common degree 56. This discharges the concrete connectivity and regularity premises. The projector identities and operator equality are now proved in `RootProjectorActual.lean`.

## The pinning probability matrix

Define $Q_{ij}=G_{ij}^2/D$. `pinning_profile_source_formula` checks this entry formula. `pinning_profile_probability_properties` shows that $Q$ is symmetric, strictly positive entrywise, and has every row and column sum one, provided $G$ is symmetric and strictly positive entrywise, $D>0$, and $(G^2)_{ii}=D$ everywhere. The row identity follows from symmetry: $\sum_jG_{ij}^2=(G^2)_{ii}$.

`pinning_profile_posDef` uses the Schur product theorem. For the supplied graph, each projector is positive semidefinite by symmetry and idempotence. `root_spectral_resolvent_posDef` writes $G_a$ as a positive multiple of the identity plus a positive semidefinite sum. `root_pinning_profile_posDef` therefore proves $Q_a$ positive definite. `pinning_profile_relation_constant` shows that a resolvent constant on relation classes gives a profile constant on those classes, with value $g(s)^2/D$. `root_spectral_resolvent_class` identifies the concrete resolvent as a relation-class function. `root_class_dual_orthogonality` and `root_class_dual_reconstruction` give the exact inverse transformation of any five class values, so `root_pinning_profile_expansion` establishes the actual projector expansion of $Q_a$.

## Why nonconstant factors are strictly between zero and one

For a finite matrix $Q$ whose entries are strictly positive, whose rows sum to one, and which is positive definite, consider a nonzero vector $x$ with $\sum_i x_i=0$ and $Qx=h x$. The zero sum forces $x$ to have a positive maximum and a smaller entry. At that maximum, every entry of the corresponding row of $Q$ is positive, so its weighted average is strictly below the maximum. Hence $h<1$. Positive definiteness gives $x^TQx>0$, while $x^TQx=h\lVert x\rVert^2$, so $h>0$. Lean checks the finite-sum details in `positive_stochastic_posDef_zero_sum_eigen_factor_bounds`.

`pinning_profile_zero_sum_eigen_factor_bounds` applies this result to $Q=G\circ G/D$ under the explicit resolvent hypotheses above. `spectral_profile_eigen_on_projector` derives the eigenvector equation from an orthogonal projector expansion. `nonconstant_projector_range_zero_sum` proves that any sector orthogonal to the constant averaging projector has zero sum. `nonzero_matrix_has_nonzero_projected_vector` constructs a nonzero mode from any nonzero projector. Consequently `pinning_profile_nonconstant_nonzero_sector_bounds` proves $0<h_s<1$ for every nonzero nonconstant projector, conditional on the stated resolvent properties, projector identities and expansion. `root_pinning_nonzero_factor_bounds` discharges these premises and proves $0<h_l(a)<1$ for every nonconstant source-root sector and every $a>0$.

## What the filter preserves

For an established expansion $Q_a=\sum_s h_s(a)P_s$, `spectral_kernel_product` and `spectral_kernel_sandwich` prove

$$Q_a\Bigl(\sum_s f_s(R)P_s\Bigr)Q_b
=\sum_s h_s(a)f_s(R)h_s(b)P_s.$$

Thus any fixed filter that extracts sector $l$ returns $h_l(a)f_l(R)h_l(b)$. `fixed_profile_preserves_any_sector_filter` checks this for every coefficient vector. `root_pinning_zero_factor` proves $h_0(a)=1$ for the actual graph. `root_fixed_pinning_preserves_sector_filter` proves the two-sided $h_l(a)h_l(b)$ multiplier for every filter that extracts the selected sector from an unpinned spectral kernel. `rootSectorTraceFilter` is one explicit such filter on the actual root graph; Lean proves its coefficient extraction and pinning response.

## Concrete graph binding

The supplied 240 doubled roots, degree 56 and positive-edge connectivity are Lean-checked. `RootReflectionOrbit.lean` proves the five-class intersection counts for every root pair using eight coordinate-verified reflections. `RootProjectorActual.lean` proves the printed matrices are complete pairwise-orthogonal idempotents and expands the actual Laplacian at levels $0,28,48,58,60$.

`RootPinningConcrete.lean` proves for every $a>0$ that the displayed $G_a$ is the two-sided inverse of $L+aI$ and has strictly positive entries. Its common square diagonal is exactly $D_a=(1/240)\sum_l d_l/(\lambda_l+a)^2>0$. The entrywise-square profile $Q_a$ is symmetric, positive entrywise, doubly stochastic and positive definite. The exact five-class dual table supplies $Q_a=\sum_l h_l(a)T_l$, with $h_0=1$ and $0<h_l(a)<1$ for each $l>0$. The profile-sandwich theorem gives the stated $h_l(a)h_l(b)f_l(R)$ factor.

These are finite graph and response-model statements. Positive-mass, maintenance and backreaction requirements for a physical source remain separate.

[[PUB04 - Root intersection symmetry proof|The root intersection bridge]] documents the source-bound geometry behind the spectral projectors.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
