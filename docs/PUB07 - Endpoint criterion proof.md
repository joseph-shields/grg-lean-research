# PUB07 — endpoint criterion

**Source:** Proposition 4.1 and the required expanding-history definition in Section 1 of the supplied PUB07 paper.

**Status:** Lean checked for the exact homogeneous FLRW radiation equations with $m>0$, $k>0$, and $\Lambda>0$. Both directions of the printed endpoint criterion are proved. The [[PUB07 - Supercritical source formula proof|source hyperbolic family]] is checked equal to the exponential branch used here. The explicit critical branches, their local signed exchange, and the subcritical turn with both physical scale-factor equations are checked separately.

## The potential and the threshold

The source conformal-time radiation equation uses

$$
F(a)=\frac m3-ka^2+\frac\Lambda3a^4.
$$

`radiationPotential` is exactly this polynomial. Put $E=3k/(2\Lambda)$. `radiation_potential_square_completion` proves

$$
F(a)=\frac\Lambda3(a^2-E)^2+\frac m3-\frac{3k^2}{4\Lambda}.
$$

The minimum is attained at $a=\sqrt E$. Consequently `radiation_potential_pos_iff_threshold` proves, with no numerical approximation,

$$
\bigl(\forall a\ge0,\ F(a)>0\bigr)
\quad\Longleftrightarrow\quad
m\Lambda>\frac94k^2.
$$

At equality, `radiation_potential_fixed_double_root` proves the displayed Einstein-static double square. These algebraic lemmas use $k\ge0$ where possible; the source result uses $k>0$.

## Why a full history requires the strict inequality

`ExpandingRadiationHistory` records the source's finite bang time, continuity from the bang, zero radius there, positive radius and positive proper-time derivative thereafter, the proper-time form $a^2\dot a^2=F(a)$ of the first Friedmann equation, and unbounded future radius as proper time tends to infinity.

`expanding_history_attains_positive_radius` applies the intermediate value theorem between the bang and a sufficiently large future radius. Hence such a history passes through every $a>0$. Its Friedmann equation and strict expansion imply $F(a)>0$ there; $F(0)=m/3>0$. `expanding_history_requires_strict_threshold` therefore proves the necessary inequality. This excludes a full history at equality or below without assuming the source's branch classification.

## Explicit history above the threshold

Set

$$
H=\sqrt{\Lambda/3},\qquad
E=\frac{3k}{2\Lambda},\qquad
A=\frac{\sqrt{m\Lambda}-3k/2}{2\Lambda},\qquad
B=\frac{\sqrt{m\Lambda}+3k/2}{2\Lambda}.
$$

Under the strict threshold, Lean proves $H,E,A,B>0$ and $E=B-A$. Define the squared scale factor at proper time $t$ after a bang at $t=0$ by

$$
x(t)=E+A e^{2Ht}-B e^{-2Ht},\qquad a(t)=\sqrt{x(t)}.
$$

This is the exact exponential form of the [[PUB07 - Supercritical source formula proof|source hyperbolic family]]. `supercritical_squared_radius_at_bang` gives $x(0)=0$; the exact derivative is $x'=2H(Ae^{2Ht}+Be^{-2Ht})>0$. Thus $a(t)>0$ and $\dot a(t)>0$ for every $t>0$. Lean proves the squared-radius energy identity, lifts it through the square root, and verifies the first proper-time Friedmann equation $a^2\dot a^2=F(a)$ at every positive time. `supercritical_radius_acceleration` separately differentiates the branch again and verifies the source's second equation,

$$
\frac{\ddot a}{a}=\frac\Lambda3-\frac{m}{3a^4}.
$$

The positive growing exponential proves $a(t)\to\infty$ as $t\to\infty$, so the future proper-time endpoint is infinite.

## Finite remaining conformal duration

Lean proves that after some finite $T>0$,

$$
x(t)\ge \frac A2 e^{2Ht}
\quad\text{and therefore}\quad
\frac1{a(t)}\le \sqrt{\frac2A}\,e^{-Ht}
\qquad(t\ge T).
$$

The exponential majorant is integrable on $(T,\infty)$. On every compact interval $[t_0,T]$ with $t_0>0$, $1/a(t)$ is continuous and integrable. `supercritical_finite_remaining_conformal_duration` combines the two parts: $\int_{t_0}^{\infty}dt/a(t)$ is finite for **every** $t_0>0$. This proves the required finite remaining conformal time directly from the constructed solution.

`FullRadiationHistory` joins both Friedmann equations and all four endpoint properties in one checked contract. `pub07_proposition_4_1` proves that such a history exists **if and only if** $m\Lambda>9k^2/4$. The construction verifies the physical endpoint properties directly, so it does not need the source proof's inverse-radius time integrals. It does not establish a claim of geodesic completeness at the bang.

The separate [[PUB07 - Conditional incompatibility proof|Corollary 4.2 proof]] uses the necessary direction. The printed critical upper/lower formulas and [[PUB07 - Signed critical bridge proof|local signed exchange]] are separately Lean checked. The [[PUB07 - Subcritical turning proof|subcritical turn and physical equations]] are checked as supporting work; density-conservation derivation and metric-level curvature calculation remain open.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Source paper]].
