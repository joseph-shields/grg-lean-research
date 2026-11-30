# PUB07 — reciprocal dust and fluid powers

**Source:** Section 6 of the working manuscript. The exact Lean statements are in `Continuance/ReciprocalRadiation/DustPowerDuality.lean`.

**Status:** Lean checks the conformal-time coefficient map, the signed cubic sign, and the conserved-fluid power identity. These are homogeneous scale-factor statements. They do not establish a physical matter conversion across the crossover.

Let the old conformal equation, for a positive scale factor, be

$$
(a_-')^2=F_-(a_-),\qquad
F_-(a)=\frac{m_r}{3}+\frac{d_m}{3}a-ka^2+\frac{\Lambda_-}{3}a^4.
$$

For $a_+=b/a_-$ with $a_-\ne0$ and $b\ne0$, the chain rule gives $a_+'=-ba_-'/a_-^2$. Lean proves the exact polynomial identity

$$
\left(\frac{b}{a_-^2}\right)^2 F_-(a_-)
=\frac{b^2\Lambda_-}{3}-ka_+^2
 +\frac{d_m}{3b}a_+^3+\frac{m_r}{3b^2}a_+^4.
$$

The separate derivative theorem and squared-equation theorem bind this algebra to a differentiable old scale factor. If the chart is instead **signed**, $a_+=-b/a_-$, Lean proves the corresponding polynomial has $-d_m a_+^3/(3b)$. This is an algebraic sign in that chart; a positive physical next-side dust density does not follow.

For a separately conserved constant-$w$ fluid, the source supplies the conformal power $p=1-3w$. For all real $p$ and **positive** $a,b$, Lean checks the full real-power identity

$$
\left(\frac b{a^2}\right)^2 a^p
=b^{p-2}\left(\frac ba\right)^{4-p}.
$$

Consequently $p\mapsto4-p$ and $w_+=-2/3-w_-$. In particular, dust power $1$ becomes cubic power $3$ with effective $w_+=-2/3$, and radiation power $0$ becomes quartic power $4$ with effective $w_+=-1$. The factor $b^{p-2}$ changes the coefficient; it must not be dropped. This power law uses positive magnitudes and does not by itself define a signed real power for a negative continued scale factor.

The source's matter-era trace relation, physical positivity, and matching equations remain separate. This proof does not extend the radiation-only obstruction theorem to dust or derive microscopic dust-to-wall conversion.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
