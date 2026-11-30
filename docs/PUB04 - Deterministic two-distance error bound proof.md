# PUB04 — deterministic two-distance error bound

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Corollary 6.3 — Deterministic two-distance error bound|Corollary 6.3]].
**Formal status:** Lean checked for the source's exact positive normalized signals, exact radii and separate relative-error budgets. The physical finite-source derivation of those exact signals remains partial under Theorem 6.2.

## Error model and logarithms

At exact radii $R_1<R_2$, let each measured normalized signal be $\widehat F_i=F_i(1+e_i)$, with $|e_i|\leq\delta_i<1$ and $\delta_i\geq0$. Thus $1+e_i>0$ and every logarithm is defined on a positive signal. The same positive amplitude is used at both radii, so $F_i=\mathcal A e^{-\kappa R_i}$ gives the exact slope $\kappa$.

The difference between measured and exact slopes is

$$\widehat\kappa-\kappa
=\frac{\log(1+e_1)-\log(1+e_2)}{R_2-R_1}.$$

`measured_two_distance_rate_error_bound` proves this algebra for arbitrary positive exact signals, and `exponential_two_distance_error_bound` combines it with the fixed-amplitude exponential rate identity.

## Sharp endpoint bounds

The logarithm increases on positive inputs. The largest positive numerator occurs at $e_1=\delta_1$, $e_2=-\delta_2$ and equals $\log((1+\delta_1)/(1-\delta_2))$. The most negative numerator occurs at $e_1=-\delta_1$, $e_2=\delta_2$ and equals $-\log((1+\delta_2)/(1-\delta_1))$. Lean checks both inequalities in `two_distance_log_error_bounds` and both endpoint equalities in `two_distance_lower_endpoint` and `two_distance_upper_endpoint`.

Therefore `deterministic_two_distance_error_bound` proves

$$|\widehat\kappa-\kappa|\leq
\frac{1}{R_2-R_1}\max\left\{
\log\frac{1+\delta_2}{1-\delta_1},
\log\frac{1+\delta_1}{1-\delta_2}\right\}.$$

The bound concerns positive normalized signals at exact distances. It does not incorporate distance uncertainty, separately varying calibration gains or a stochastic noise distribution. Those require separate assumptions.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
