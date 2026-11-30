# PUB04 — spectral Green function

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 2.1 — Spectral Green function|Proposition 2.1]].
**Formal status:** Partial. The radial derivatives and the homogeneous field equation away from the source are Lean checked. The distributional point-source normalization, decay/uniqueness claim and matrix projector assembly are open.

## Fixed field model

The source uses a real symmetric graph Laplacian $L$ with orthogonal spectral projectors $P_\lambda$, $Z=I+\eta L$, $\mu>0$ and $\eta\geq0$. Its static operator is $-Z\nabla^2+\mu^2L$ on ordinary three-dimensional space. The internal graph labels are field components, not spatial dimensions.

On an $L$-eigenspace with eigenvalue $\lambda$, the kinetic factor is $1+\eta\lambda$ and $\kappa_\lambda^2=\mu^2\lambda/(1+\eta\lambda)$. For $R>0$, define $y_\kappa(R)=e^{-\kappa R}/R$. Lean checks its two radial derivatives:

$$y_\kappa'=-\frac{e^{-\kappa R}(\kappa R+1)}{R^2},\qquad
 y_\kappa''=\frac{e^{-\kappa R}(\kappa^2R^2+2\kappa R+2)}{R^3}.$$

Substitution proves $-(y_\kappa''+2y_\kappa'/R)+\kappa^2y_\kappa=0$. With the checked mass relation $(1+\eta\lambda)\kappa^2=\mu^2\lambda$, this gives the homogeneous radial field equation on that sector. `yukawa_radial_hasDerivAt`, `yukawa_radial_first_hasDerivAt`, `yukawa_radial_helmholtz_away_from_source` and `sector_radial_field_equation_away_from_source` are the relevant declarations in `Continuance/SourcePairFiltering/GreenFunction.lean`. The zero sector reduces to $1/R$.

## Open proof steps

To certify the proposition's **point** Green matrix, the proof must establish the $4\pi$ small-sphere flux or an equivalent distributional identity at $R=0$, the decay/uniqueness condition at infinity, and the finite spectral-projector assembly giving $K(R)=P_0+\sum_{\lambda>0}e^{-\kappa_\lambda R}P_\lambda/(1+\eta\lambda)$. The checked $R>0$ equation by itself does not fix the delta normalization. No full Green-function claim is made yet.

The supplied computations are finite model checks. They do not replace the distributional or spectral proof.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
