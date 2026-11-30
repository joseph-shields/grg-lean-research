# PUB04 — spectral Green function

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 2.1 — Spectral Green function|Proposition 2.1]].
**Formal status:** Partial. The radial derivatives, homogeneous field equation away from the source, shrinking-sphere flux, sector decay and finite abstract projector assembly away from the source are Lean checked. The distributional point-source identity, uniqueness and concrete root-graph spectral binding are open.

## Fixed field model

The source uses a real symmetric graph Laplacian $L$ with orthogonal spectral projectors $P_\lambda$, $Z=I+\eta L$, $\mu>0$ and $\eta\geq0$. Its static operator is $-Z\nabla^2+\mu^2L$ on ordinary three-dimensional space. The internal graph labels are field components, not spatial dimensions.

On an $L$-eigenspace with eigenvalue $\lambda$, the kinetic factor is $1+\eta\lambda$ and $\kappa_\lambda^2=\mu^2\lambda/(1+\eta\lambda)$. For $R>0$, define $y_\kappa(R)=e^{-\kappa R}/R$. Lean checks its two radial derivatives:

$$y_\kappa'=-\frac{e^{-\kappa R}(\kappa R+1)}{R^2},\qquad
 y_\kappa''=\frac{e^{-\kappa R}(\kappa^2R^2+2\kappa R+2)}{R^3}.$$

Substitution proves $-(y_\kappa''+2y_\kappa'/R)+\kappa^2y_\kappa=0$. With the checked mass relation $(1+\eta\lambda)\kappa^2=\mu^2\lambda$, this gives the homogeneous radial field equation on that sector. `yukawa_radial_hasDerivAt`, `yukawa_radial_first_hasDerivAt`, `yukawa_radial_helmholtz_away_from_source` and `sector_radial_field_equation_away_from_source` are the relevant declarations in `Continuance/SourcePairFiltering/GreenFunction.lean`. The zero sector reduces to $1/R$.

## Flux and decay

For every $\kappa$ and every $R>0$, Lean proves the exact outward flux of the unnormalized radial factor through a radius-$R$ sphere:

$$-4\pi R^2 y_\kappa'(R)=4\pi e^{-\kappa R}(\kappa R+1).$$

The right side tends to $4\pi$ as $R\downarrow0$. This gives the source's **small-sphere flux coefficient** and fixes the coefficient $1/(4\pi)$ *if* the distributional divergence theorem identifies that flux with a point mass. Lean also proves $y_\kappa(R)\to0$ as $R\to\infty$ for every $\kappa\ge0$, including the zero mode $1/R$. These are `yukawa_sphere_flux_formula`, `yukawa_sphere_flux_tendsto` and `yukawa_radial_tendsto_zero_atTop` in `Continuance/SourcePairFiltering/GreenFunction.lean`.

## Finite matrix assembly away from the source

`GreenAssembly.lean` defines the matrix $G(R)=\sum_s y_{\kappa_s}(R)P_s/[4\pi(1+\eta\lambda_s)]$ for a finite family of mutually orthogonal projectors. Lean proves, entry by entry, that the separately assembled first and second radial matrices are the **actual derivatives** of $G$. Under the printed sector relation $(1+\eta\lambda_s)\kappa_s^2=\mu^2\lambda_s$, it then proves the full matrix radial equation

$$-Z\bigl(G''+2G'/R\bigr)+\mu^2LG=0\qquad(R>0),$$

where $Z=\sum_s(1+\eta\lambda_s)P_s$ and $L=\sum_s\lambda_sP_s$. The proof uses projector orthogonality to multiply the finite sums coefficientwise, then applies the already checked equation to each sector. `green_matrix_zero_plus_screened` separates a declared zero sector into $P_0/(4\pi R)$ plus the remaining finite sum. The exact declarations are `green_matrix_hasDerivAt`, `green_matrix_first_hasDerivAt`, `green_matrix_radial_equation` and `green_matrix_zero_plus_screened`.

This is a conditional finite spectral assembly; the source's **specific** 240-root Laplacian and projectors have not yet been identified with the declared matrices.

## Open proof steps

To certify the proposition's **point** Green matrix, the proof must turn the checked shrinking-sphere flux into a distributional delta identity at $R=0$, prove uniqueness in a declared decaying function or distribution class, and bind the abstract finite assembly to the source graph's concrete Laplacian, projectors, spectral levels and zero projector. The checked flux limit alone does not establish the distributional identity. No full Green-function claim is made yet.

The supplied computations are finite model checks. They do not replace the distributional or spectral proof.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
