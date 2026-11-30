# PUB07 — endpoint criterion: exact algebraic threshold

**Source:** Proposition 4.1 of the supplied PUB07 paper and its required-history definition in Section 1.

**Status:** Partial. Lean checks the exact radiation Friedmann potential, its square completion, the strict all-radius positivity threshold, and the equality-case double zero. The proposition says more: it equates the threshold with existence of a *full expanding history*, including proper-time and conformal-time endpoints. That global analytic statement is still pending.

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

## What remains for Proposition 4.1

The source defines a full history through a positive expanding solution with a bang at finite past proper time, unbounded radius at infinite future proper time, and finite remaining conformal duration. To prove the full proposition in Lean, the following steps must still be formalized:

1. Construct and verify a solution of the Friedmann equations under the strict threshold.
2. Prove that $dt/da=a/\sqrt{F(a)}$ is integrable near zero, has divergent integral at infinity, while $d\eta/da=1/\sqrt{F(a)}$ has a convergent integral at infinity.
3. At equality, prove the two explicit critical expanding branches each miss one required endpoint and cannot be spliced through $a_E$ at finite time.
4. Below equality, prove the bang branch reaches a first turning radius before a forbidden interval and cannot stay expanding to infinity.

The algebraic positivity theorem is a necessary component of those steps; it is not presented as a proof of the global endpoint equivalence. The downstream conditional incompatibility Corollary 4.2 remains pending.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Source paper]].
