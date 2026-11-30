# PUB07 — inverse of the old conformal coordinate

**Source:** the FLRW relation $d\eta=dt/a$ and the Section 5 explicit supercritical old branch. The exact Lean statements are in `Continuance/ReciprocalRadiation/OldConformalImageInverse.lean`.

**Status:** Lean constructs one inverse on the full positive-proper-time image of the checked conformal coordinate. It has the physical derivative and signed inverse-scale ODE at every image point. Its proper time diverges, and its inverse radius tends to zero, as conformal time approaches the finite future endpoint from below. Later [[PUB07 - Old conformal endpoint derivative proof|endpoint]] and [[PUB07 - Global old and local signed correspondence proof|backward uniqueness]] proofs close the scalar correspondence.

For the explicit expanding old radius $a_-(t)$ and positive origin $t_0$, let

$$
\eta(t)=\int_{t_0}^{t}\frac{du}{a_-(u)},\qquad
E=\int_{(t_0,\infty)}\frac{du}{a_-(u)}.
$$

The [[PUB07 - Old conformal coordinate proof|coordinate proof]] established $d\eta/dt=1/a_->0$, strict increase and $\eta(t)\to E$. Lean now defines the unique inverse $t(\eta)$ on the image of positive proper times and proves both inverse identities there. The image is open. Its local agreement with the inverse-function-theorem charts gives, for every image value,

$$
\frac{dt}{d\eta}=a_-(t(\eta))>0,
\qquad
\frac{d}{d\eta}\frac1{a_-(t(\eta))}
=-\sqrt{P\!\left(\frac1{a_-(t(\eta))}\right)},
\quad P(s)=\frac\Lambda3-ks^2+\frac m3s^4.
$$

Lean also proves $\eta(t)<E$ for every finite positive $t$, and that every value $0<\eta<E$ belongs to the coordinate image. As $\eta\uparrow E$, the inverse satisfies $t(\eta)\to+\infty$, hence $1/a_-(t(\eta))\to0$. This is a one-sided limit along the physical old domain.

This module does not itself establish the endpoint derivative. The later [[PUB07 - Old conformal endpoint derivative proof|one-sided derivative]] and [[PUB07 - Global old and local signed correspondence proof|backward uniqueness]] proofs do. The image inverse is assigned an arbitrary value off its image; this assignment has no physical meaning. No generic metric or matter-field continuation is inferred.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
