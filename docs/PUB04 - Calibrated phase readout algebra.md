# PUB04 — calibrated two-distance phase algebra

**Source:** current working PUB04 paper, lines 435–440. **Status:** the algebra is Lean checked as `PUB04/CALIBRATED-PHASE-ALGEBRA` under an explicit linear phase-calibration premise.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Fixed-sector force proof|Force readout]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

## Exact contract

Let the fixed-sector potential at separation $R>0$ be $V(R)=\mathcal C F(R)/R$. Assume an **unwrapped, calibrated linear phase readout** with fixed dwell time $T$ and nonzero $\hbar$:

$$
\phi_{12}=-\frac{T}{\hbar}\bigl(V(R_1)-V(R_2)\bigr).
$$

Lean substitutes the same potential at both distances and checks the printed formula:

$$
\phi_{12}=-\frac{\mathcal C T}{\hbar}
\left[\frac{F(R_1)}{R_1}-\frac{F(R_2)}{R_2}\right].
$$

The proof permits any fixed radial envelope $F$, with $R_1,R_2>0$. It checks the sign, common coupling and two-distance subtraction in `Continuance/SourcePairFiltering/CalibratedPhase.lean`. The linear calibration law itself is an input assumption. Establishing it for an apparatus, resolving a wrapped phase and modelling count likelihoods require measurement evidence. The theorem does not equate a signed mean of raw fringe intensities with a signed mean of phases.
