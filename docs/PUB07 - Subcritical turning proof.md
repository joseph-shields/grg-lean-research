# PUB07 — subcritical turn and recollapse

**Source:** Section 4.1, “An explicit check away from the threshold,” and its displayed hyperbolic family. The exact Lean declarations are in `Continuance/ReciprocalRadiation/SubcriticalBranches.lean`.

**Status:** Lean checked for the printed squared-radius formula, its positive physical interval, turning maximum, second zero, the two displayed equations for $x=a^2$, and both physical Friedmann equations for $a=\sqrt x$ on that interval.

Let $m,k,\Lambda>0$ and $m\Lambda<9k^2/4$. Set

$$
H=\sqrt{\Lambda/3},\quad E=\frac{3k}{2\Lambda},\quad
r=\frac{4m\Lambda}{9k^2},\quad q=\sqrt r,\quad
u=2H(t-t_B).
$$

Lean proves $0<r<1$ and $0<q<1$. The checked source formula is

$$
x(t)=E\,y(u),\qquad y(u)=1-\cosh u+q\sinh u.
$$

Put $v=\operatorname{arctanh}q>0$. Since $q=\tanh v$, the exact shift identity is

$$
y(u)=\frac{\cosh v-\cosh(u-v)}{\cosh v}.
$$

It follows that $y(0)=y(2v)=0$, $y(u)>0$ for $0<u<2v$, and $y(u)<0$ for $u>2v$. Lean also proves $y'(v)=0$ and $y(u)\le y(v)$ for every real $u$. In proper time the turn is $t_T=t_B+v/(2H)$ and the second zero is $t_R=t_B+v/H$; the physical squared radius is positive throughout $t_B<t<t_R$. These statements identify the finite positive-radius interval without relying on a plotted curve.

The checked differential identities are

$$
\left(\frac{dy}{du}\right)^2=(y-1)^2+q^2-1,
\qquad \frac{d^2y}{du^2}=y-1,
$$

and, after the proper-time substitution,

$$
\dot x^2=4H^2\left[(x-E)^2+E^2(r-1)\right],
\qquad \ddot x=4H^2(x-E).
$$

The Lean file proves the first and second derivatives explicitly. It then uses $a=\sqrt x$ only where $x>0$ and verifies the physical equations

$$
a^2\dot a^2=\frac m3-ka^2+\frac\Lambda3a^4,
\qquad
\frac{\ddot a}{a}=\frac\Lambda3-\frac{m}{3a^4}.
$$

The branch remains a supporting calculation and does not change the checked scope of Proposition 4.1. It does not assert that this finite interval can be extended as an expanding history through the forbidden squared-radius range.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
