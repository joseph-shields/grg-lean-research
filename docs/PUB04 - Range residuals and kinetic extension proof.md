# PUB04 — range residuals and kinetic extension

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 9.1 — Range residuals and a specified kinetic extension|Proposition 9.1]].
**Formal status:** Lean checked for the exact assigned levels and the manuscript's linear and quadratic kinetic laws. This is a conditional model test, not a unique diagnosis of a kinetic extension.

## Two exact residuals

In the assigned order $l=(28,48,58,60)$, define $x_l=\kappa_l^{-2}$ and

$$\mathcal R_1=7x_{28}-36x_{48}+29x_{58},\qquad
\mathcal R_2=4x_{48}-29x_{58}+25x_{60}.$$

`assignedRangeLevel`, `firstRangeResidual` and `secondRangeResidual` encode those exact integers. `range_residuals_constant` checks both rows sum to zero. `range_residuals_reciprocal` checks that both rows also annihilate $(1/28,1/48,1/58,1/60)$. Hence the manuscript's common law $x_l=\eta/\mu^2+1/(\mu^2l)$ has both residuals zero; `original_range_law_residuals` checks that result directly.

## The specified quadratic extension

For $Z=I+\eta L+\zeta L^2$, the positive-sector rate squared is $\kappa_l^2=\mu^2l/(1+\eta l+\zeta l^2)$. `quadratic_kinetic_inverse_squared_range` proves its inverse is

$$x_l=\frac{\eta+l^{-1}+\zeta l}{\mu^2}$$

for nonzero level and $\mu^2$. `range_residuals_level` checks that the two rows acting on $(28,48,58,60)$ give exactly $(150,10)$. `range_residuals_and_quadratic_extension` combines the three pieces to prove

$$(\mathcal R_1,\mathcal R_2)=\frac{\zeta}{\mu^2}(150,10).$$

The algebraic identities require $\mu^2\ne0$ and the assigned nonzero levels. Positive kinetic eigenvalues are an additional source-model condition for interpreting these expressions as real screened inverse ranges. A residual in this direction can also arise from drift or another model error; the proposition does not identify the cause from residuals alone.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
