# PUB04 — force response of a fixed screened sector

**Source:** current working PUB04 paper, line 435. **Status:** Lean checked as `PUB04/FIXED-SECTOR-FORCE`.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Fixed finite-source range preservation proof|Exterior response]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

## Exact statement

For a fixed amplitude $A$, inverse range $\kappa$, nonzero common calibration $\mathcal C$ and separation $R>0$, write

$$
F(R)=A e^{-\kappa R},\qquad
V(R)=\frac{\mathcal C F(R)}{R}.
$$

Lean checks the paper's normalized radial-force formula:

$$
\frac{R^2}{\mathcal C}\left(-\frac{dV}{dR}\right)
=F(R)(1+\kappa R).
$$

The calculation uses the same normalization as the checked potential response. It is a derivative identity for a fixed profile, not an instrument calibration or a detector sensitivity prediction.

## Why it holds

The product and quotient rules differentiate the exponential and the geometric $1/R$ separately. Multiplying the negative derivative by $R^2/\mathcal C$ cancels the common calibration and denominator. `Continuance/SourcePairFiltering/DriftReadout.lean` checks the identity for every real fixed amplitude and inverse range with $R>0$ and $\mathcal C\ne0$.

[[PUB04 - Amplitude drift rate proof|A changing amplitude]] contributes another derivative term and cannot be treated as fixed. The [[PUB04 - Calibrated phase readout algebra|quasistatic phase formula]] is checked under a separate linear calibration premise.
