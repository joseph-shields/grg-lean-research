# PUB07 — old conformal coordinate and finite endpoint

**Source:** the FLRW convention $d\eta=dt/a$ and the finite remaining conformal duration required in the full-history definition. The exact Lean statements are in `Continuance/ReciprocalRadiation/OldConformalCoordinate.lean`.

**Status:** Lean constructs a coordinate for the explicit supercritical expanding old branch, proves its derivative, orientation and finite future limit, and constructs a differentiable inverse chart around every finite positive proper-time point. Later [[PUB07 - Global old and local signed correspondence proof|proofs]] establish the endpoint inverse regularity and old-to-local equality.

Fix a positive proper time $t_0$. For the checked [[PUB07 - Endpoint criterion proof|explicit supercritical radius]] $a_-(t)>0$ at $t>0$, define

$$
\eta_{t_0}(t)=\int_{t_0}^{t}\frac{du}{a_-(u)},\qquad
\eta_\infty(t_0)=\int_{(t_0,\infty)}\frac{du}{a_-(u)}.
$$

Lean proves $\eta_{t_0}(t_0)=0$, $d\eta_{t_0}/dt=1/a_-(t)>0$ for every positive $t$, and strict increase over the positive proper-time domain. In particular $\eta_{t_0}(t)>0$ for $t>t_0$. The earlier integrability theorem gives a finite real endpoint $\eta_\infty(t_0)$, and Lean proves $\eta_{t_0}(t)\to\eta_\infty(t_0)$ as $t\to+\infty$.

At every **finite** $t>0$, the inverse function theorem now supplies a local chart $t(\eta)$ near $\eta_{t_0}(t)$, with both local inverse identities and the exact derivative $dt/d\eta=a_-(t)>0$. Lean combines this chart with the [[PUB07 - Global branch conformal pullback proof|pullback theorem]] to prove that its inverse radius satisfies the signed ODE at that point. The result is local in conformal time at each finite proper time; the proof has not assembled a single inverse on the whole coordinate range.

This module's finite-point inverse theorem does not itself provide a full image inverse or differentiable endpoint extension. Those steps are checked in the later [[PUB07 - Old conformal image inverse proof|image inverse]], [[PUB07 - Old conformal endpoint derivative proof|endpoint derivative]] and [[PUB07 - Global old and local signed correspondence proof|backward uniqueness]] proofs.

The result is confined to the homogeneous explicit radiation branch; no metric or matter-field crossover is inferred.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
