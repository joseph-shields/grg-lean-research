# PUB07 — endpoint criterion: exact algebraic threshold

**Source:** Proposition 4.1 of the supplied PUB07 paper and its required-history definition in Section 1.

**Status:** Partial. Lean checks the exact radiation Friedmann potential, its square completion, the strict all-radius positivity threshold, the equality-case double zero, and the **necessary** direction from an actual expanding proper-time history. The proposition also requires the **sufficient** direction: constructing a full history at a strict threshold, including its proper-time and conformal-time endpoints.

## The potential and its minimum

For radiation constant $m>0$, spatial curvature $k>0$, cosmological constant $\Lambda>0$, and nonnegative scale factor $a$, the source conformal-time equation uses

$$
F(a)=\frac m3-ka^2+\frac\Lambda3a^4.
$$

`radiationPotential` is this exact polynomial. Put $x_E=3k/(2\Lambda)$. `radiation_potential_square_completion` proves, without approximation,

$$
F(a)=\frac\Lambda3(a^2-x_E)^2+\frac m3-\frac{3k^2}{4\Lambda}.
$$

Because $k\ge0$ and $\Lambda>0$, $\sqrt{x_E}$ is a permitted nonnegative radius. `radiation_potential_at_critical` evaluates the polynomial there, so the displayed constant is the actual minimum over all $a\ge0$.

## Checked threshold

`radiation_potential_pos_iff_threshold` proves the exact biconditional

$$
\bigl(\forall a\ge0,\ F(a)>0\bigr)
\quad\Longleftrightarrow\quad
m\Lambda>\frac94k^2.
$$

The forward direction evaluates at $\sqrt{x_E}$; the reverse direction adds the positive minimum to a nonnegative square. All arithmetic is real and symbolic. The Lean theorem allows $k=0$ as a harmless generalization; the source model uses $k>0$.

At $m\Lambda=9k^2/4$, `radiation_potential_fixed_double_root` proves $F(a)=\Lambda(a^2-x_E)^2/3$. `radiation_potential_fixed_not_strictly_positive` proves that the all-radius strict positivity condition fails at the critical radius. This is the algebraic Einstein-static double zero used later in the paper.

## From a global history to the strict threshold

`ExpandingRadiationHistory` records a finite bang time, continuity from that time, zero radius at the bang, positive radius and positive proper-time derivative thereafter, the source proper-time Friedmann equation $a^2\dot a^2=F(a)$, and radius tending to infinity as proper time tends to infinity. The source's full history also requires finite remaining conformal duration; this extra condition is not needed for the following implication.

`expanding_history_attains_positive_radius` uses continuity and the intermediate value theorem to show that such a history passes through every positive radius. At each attained radius, the Friedmann equation and strict expansion make $F$ positive. At radius zero, $F(0)=m/3>0$. Therefore `expanding_history_requires_strict_threshold` proves

$$
\text{expanding full-range radiation history}\quad\Longrightarrow\quad
m\Lambda>\frac94k^2.
$$

This also rules out a full history at or below the threshold. The separate printed formulas for the critical upper/lower branches and the subcritical turning branch have not been formalized.

## What remains for Proposition 4.1

The source defines a full history through a positive expanding solution with a bang at finite past proper time, unbounded radius at infinite future proper time, and finite remaining conformal duration. To prove the full proposition in Lean, the following steps must still be formalized:

1. Construct and verify a solution of the Friedmann equations under the strict threshold.
2. Prove that $dt/da=a/\sqrt{F(a)}$ is integrable near zero, has divergent integral at infinity, while $d\eta/da=1/\sqrt{F(a)}$ has a convergent integral at infinity.
3. Separately formalize the explicit critical and subcritical branch formulas if full supporting-proof coverage of the source discussion is required.

The strict-threshold **sufficiency** direction remains open, so the proposition is partial. The downstream [[PUB07 - Conditional incompatibility proof|conditional incompatibility corollary]] uses only the checked necessary direction.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Source paper]].
