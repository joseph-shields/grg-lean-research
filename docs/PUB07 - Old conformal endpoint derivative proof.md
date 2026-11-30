# PUB07 — old inverse-scale derivative at the conformal endpoint

**Source:** Section 5's inverse-scale ODE for the chosen expanding radiation branch. The exact Lean statements are in `Continuance/ReciprocalRadiation/OldConformalEndpoint.lean`.

**Status:** Lean checks the explicit old branch's inverse radius reaches zero at its finite conformal future with the one-sided derivative $-\sqrt{\Lambda/3}$. The later [[PUB07 - Global old and local signed correspondence proof|backward uniqueness proof]] establishes equality with the independently constructed local signed solution on a short old-side interval.

Let $E$ be the finite conformal endpoint and let $t(\eta)$ be the [[PUB07 - Old conformal image inverse proof|checked inverse]] for $0<\eta<E$. On that old physical domain, put $s_-(\eta)=1/a_-(t(\eta))>0$, and assign $s_-(E)=0$. The assigned value agrees with the already checked limit $s_-(\eta)\to0$ as $\eta\uparrow E$.

For every $0<\eta<E$, Lean has checked

$$
s_-'(\eta)=-\sqrt{P(s_-(\eta))},\qquad
P(s)=\frac\Lambda3-ks^2+\frac m3s^4.
$$

The vector field is continuous at $s=0$, with value $-\sqrt{\Lambda/3}$. Lean applies a one-sided derivative-extension theorem to the continuous endpoint value and the interior derivative limit. The conclusion is

$$
\left.\frac{d s_-}{d\eta}\right|_{E^-}
=-\sqrt{\Lambda/3}.
$$

This derivative belongs to the **old-side extension**; it does not by itself prove a two-sided physical scale factor. The later [[PUB07 - Global old and local signed correspondence proof|backward uniqueness theorem]] compares this extension with the [[PUB07 - Local signed continuation proof|local signed ODE solution]] at their common zero and proves coincidence on a short old-side interval. Metric and field crossover claims remain separate.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
