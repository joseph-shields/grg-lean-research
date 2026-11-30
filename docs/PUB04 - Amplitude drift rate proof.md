# PUB04 — amplitude drift in a logarithmic range estimate

**Source:** current working PUB04 paper, line 433. **Status:** Lean checked as `PUB04/AMPLITUDE-DRIFT-RATE` for the stated positive differentiable amplitude.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Fixed finite-source range preservation proof|Fixed-profile response]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

## Exact statement

If a single isolated sector has response $F(R)=\mathcal A(R)e^{-\kappa R}$, where $\mathcal A(R)>0$ and is differentiable at the separation being examined, Lean proves

$$
-\frac{d}{dR}\log F(R)
=\kappa-\frac{\mathcal A'(R)}{\mathcal A(R)}.
$$

A fixed amplitude has zero derivative and returns the inverse range $\kappa$. A changing amplitude contributes an extra term. This proves the paper's warning about reading a slope while source profiles drift; it does not identify which physical mechanism changed the amplitude.

## Proof and boundary

Differentiate $F=\mathcal A e^{-\kappa R}$ using the product rule, then apply the logarithm derivative because $F(R)>0$. Division by the positive factors cancels the exponential, leaving $\kappa-\mathcal A'/\mathcal A$. `Continuance/SourcePairFiltering/DriftReadout.lean` checks that calculation for every positive differentiable amplitude and real $\kappa$.

The force factor and the conditional [[PUB04 - Calibrated phase readout algebra|phase algebra]] are separate readout claims in the [[PUB04 - Unnumbered assertions inventory|source-line inventory]]. Laboratory pinning stability and amplitude calibration need physical evidence.
