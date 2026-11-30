# PUB07 — global branch conformal pullback

**Source:** Section 5, the supercritical old branch and inverse-scale ODE. The exact Lean statements are in `Continuance/ReciprocalRadiation/GlobalConformalPullback.lean`.

**Status:** Lean checks that the explicit old proper-time branch has inverse scale tending to zero, and that its inverse scale satisfies the source signed ODE under any differentiable conformal-time parametrization with $dt/d\eta=a_-$. Later [[PUB07 - Global old and local signed correspondence proof|coordinate and backward uniqueness proofs]] construct the endpoint chart and identify the old overlap.

The checked [[PUB07 - Endpoint criterion proof|supercritical branch]] gives a positive expanding radius $a_-(t)$ for every $t>0$ when $m,k,\Lambda>0$ and $m\Lambda>9k^2/4$. It solves the proper-time first Friedmann equation, has positive derivative, and grows without bound. Lean therefore proves $s_-(t)=1/a_-(t)\to0$ as $t\to+\infty$.

At each finite $t>0$, the exact polynomial identity is

$$
P(1/a_-)=\frac{F(a_-)}{a_-^4},\qquad
P(s)=\frac\Lambda3-ks^2+\frac m3s^4,
\quad F(a)=\frac m3-ka^2+\frac\Lambda3a^4.
$$

The proper-time energy equation $a_-^2\dot a_-^2=F(a_-)$ and $\dot a_->0$ yield $\sqrt{P(1/a_-)}=\dot a_-/a_-$. For any differentiable $t(\eta)$ with $t(\eta)>0$ and $dt/d\eta=a_-(t(\eta))$, Lean applies the chain rule and proves

$$
\frac{d}{d\eta}\frac1{a_-(t(\eta))}
=-\sqrt{P\!\left(\frac1{a_-(t(\eta))}\right)}.
$$

The conformal-time parametrization is an **explicit premise** of this module's last theorem. The later [[PUB07 - Old conformal coordinate proof|coordinate]], [[PUB07 - Old conformal image inverse proof|image inverse]], [[PUB07 - Old conformal endpoint derivative proof|endpoint derivative]] and [[PUB07 - Global old and local signed correspondence proof|backward uniqueness]] proofs supply the finite-endpoint and old-overlap steps. The endpoint coordinate there is $E$ rather than zero; shifting $x=\eta-E$ gives the local equation centered at zero.

No metric-level or matter-field continuation is inferred.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
