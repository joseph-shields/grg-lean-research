# PUB04 — weak harmonic decay proof map

**Purpose:** Explain the checked weak-to-classical argument for the massless part of the Green matrix in current Proposition 2.1. The actual graph and source equation are formalized.

[[PUB04 - Green admissibility and equality contracts|Admissibility and equality]] · [[PUB04 - Spectral Green function proof|Green proof]] · [[PUB04 - Proof Package|PUB04 package]]

## Exact field entering the argument

Let $D:\mathbb R^3\to\mathbb R^{240\times240}$ be continuous, tend to zero at spatial infinity, and give $G+D$ the same distributional point source as the concrete Green matrix $G$. The checked bounded-tempered bridge shows that all four positive graph projections of $D$ vanish as distributions. For each matrix entry, set

$$u_{ij}(x)=(P_0D(x))_{ij}. $$

Lean proves that $u_{ij}$ is continuous, tends to zero at infinity, and is represented by the **actual** zero-projected tempered distribution. Its weak harmonic identity is

$$\int_{\mathbb R^3}u_{ij}(x)\,\Delta\varphi(x)\,dx=0
\qquad\text{for every complex Schwartz test }\varphi.$$

The field-to-distribution pairing and this integral identity are checked in `root_bounded_projected_entry_action`, `root_projected_entry_continuous_decay`, and `root_continuous_decaying_zero_projected_weak_harmonic_integral`. Continuity fixes the pointwise representative once its distribution is shown to be zero.

## Mollifier route

For a normalized nonnegative smooth bump $\rho_\varepsilon$ supported in the ball of radius $\varepsilon$, define

$$u_\varepsilon(x)=\int_{\mathbb R^3}\rho_\varepsilon(x-y)u_{ij}(y)\,dy.$$

The explicit Lean family `greenWeakBump n` has inner radius $1/(n+1)$ and outer radius $2/(n+1)$. Mathlib's normalization gives integral one. Lean checks that the outer radius tends to zero, each convolution is $C^2$, and the convolutions converge to $u_{ij}(x)$ at every point. This is bound to the actual projected entry by `root_zero_projected_mollifier_recovers` and `root_zero_projected_mollifier_smooth`. Lean also checks that every fixed mollification of this entry tends to zero at infinity, by dominated convergence (`greenWeakBump_convolution_decay` and `root_zero_projected_mollifier_decay`). `continuous_zero_of_greenWeakBump_convolution_zero` checks the final recovery step if every mollification is zero.

The last analytic transfer is now checked for these exact convolutions:

**Weak harmonicity becomes classical harmonicity.** Differentiate under the compactly supported integral. For fixed $x$, the function $y\mapsto\rho_\varepsilon(x-y)$ is a smooth compact test, so the checked weak identity gives
   $$\Delta u_\varepsilon(x)=\int u_{ij}(y)\,\Delta_y\rho_\varepsilon(x-y)\,dy=0.$$
Lean constructs this translated normalized bump as an actual Schwartz test in `greenWeakBump_translated_test` and instantiates the zero weak pairing in `root_zero_projected_translated_bump_weak`. `greenWeakBump_convolution_laplacian_integral` differentiates the exact convolution twice and exchanges the finite directional-derivative sum with the integral. `greenWeakBump_translated_test_laplacian_apply` checks that reflecting the spatial argument changes the sign of each first derivative and cancels in the second derivative. `root_zero_projected_mollifier_harmonic` identifies the resulting integral with the checked zero weak pairing. The decay proof bounds the integrand by an integrable multiple of the bump norm and uses the fact that each translated value of $u_{ij}$ tends to zero off compact sets.

`harmonic_complex_spatial_unique` applies the existing real maximum-principle theorem to the real and imaginary parts of each $u_\varepsilon$. Each mollification is zero, and pointwise recovery forces $u_{ij}=0$ in `root_zero_projected_continuous_decay_entry_zero`. The four positive projections were already zero as tempered distributions; `root_positive_projected_continuous_decay_entry_zero` turns each into pointwise zero using smooth compact tests and continuity. Projector completeness then gives **$D(x)=0$ for every $x$** in `root_continuous_decaying_admissible_point_source_unique`. No simulation substitutes for an analytic implication.

## Status boundary

The continuous-decay competitor theorem is checked in Lean under the exact hypotheses stated above. Current authoritative 0.1g Proposition 2.1 states this globally continuous decaying same-source class and its pointwise conclusion.

[[PUB04 - Green admissibility and equality contracts|Admissibility and equality]] · [[PUB04 - Proof Package|PUB04 package]]
