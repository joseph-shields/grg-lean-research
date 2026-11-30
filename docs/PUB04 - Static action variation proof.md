# PUB04 — static action variation

**Source:** current working PUB04 `paper.tex`, lines 57–68. **Formal status:** the variational derivation of the displayed static operator is Lean checked for smooth finite-component fields and ordinary sources under the explicit full-space integrability conditions below. The point-source Green equation is a separate distributional result in [[PUB04 - Spectral Green function proof|Proposition 2.1]].

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]] · [[PUB04 - Green admissibility and equality contracts|Point-source scope]]

## What the action says

For a symmetric graph Laplacian $L$, set $Z=I+\eta L$. On ordinary three-dimensional Euclidean space, the paper writes

$$
S[\Phi]=\frac12\int_{\mathbb R^3}
\left[\sum_{a=1}^{3}(\partial_a\Phi)^TZ(\partial_a\Phi)
+\mu^2\Phi^TL\Phi-2j^T\Phi\right]d^3x.
$$

Let $h$ be a smooth compactly supported variation of every internal component. The base action and the first two variation coefficients are assumed integrable. These are the conditions under which the full-space integral and its derivative at $t=0$ are defined in this proof. Lean checks the exact quadratic expansion of $S[\Phi+th]$ and hence its first derivative:

$$
\left.\frac{d}{dt}S[\Phi+th]\right|_{t=0}
=\int_{\mathbb R^3}\left[\sum_a(\partial_a h)^TZ(\partial_a\Phi)
+\mu^2 h^TL\Phi-j^Th\right]d^3x.
$$

`StaticActionVariation.lean` proves this for any finite number of internal components and spatial directions. Symmetry of $L$ gives symmetry of $Z$ and combines the two cross terms. No positivity of $\mu$ or $\eta$ is needed for this algebra.

## Boundary term and field equation

`StaticActionSpatialIBP.lean` uses **actual Euclidean derivatives** of the component fields. A compactly supported test kills the boundary term in each spatial direction. Lean proves the scalar directional integration-by-parts identity, lifts it through the finite matrix and three spatial directions, and identifies the sum of second directional derivatives with Mathlib's Euclidean Laplacian. The result is

$$
\left.\frac{d}{dt}S[\Phi+th]\right|_{t=0}
=\int_{\mathbb R^3}h^T\bigl[-Z\nabla^2\Phi+\mu^2L\Phi-j\bigr]d^3x.
$$

For every admitted compact test, Lean proves that stationarity is **equivalent to the weak field equation** for exactly the operator printed in the paper. If the residual is continuous, Lean also uses the compact-test fundamental lemma componentwise to conclude the pointwise equation at every spatial point. This latter conclusion applies to ordinary sufficiently regular sources; it does not reinterpret a Dirac point source as a continuous function. The distributional point Green proof remains [[PUB04 - Spectral Green function proof|separate]].

The field equation is the adopted static model. This variation establishes its mathematical origin from the written quadratic action; it does not derive the Abelian gauge interpretation, source actuation, loop effects or backreaction.
