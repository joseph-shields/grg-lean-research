# PUB05 — arbitrary Hermitian positivity radius

**Source:** current working paper 0.1c, line 72. **Status:** Lean checked as `PUB05/HERMITIAN-POSITIVITY-RADIUS`.

[[PUB05 - Proof Package|Numbered results]] · [[PUB05 - Supporting claims and evidence|Supporting claims]] · [[PUB05 - Unnumbered assertions inventory|Source-line map]]

## The exact claim

Let $D$ be any nonzero, traceless Hermitian $4\times4$ matrix. Write $\|D\|_2$ for its **operator norm** on the four-dimensional complex Hilbert space. For every real $0<\epsilon<\|D\|_2^{-1}$, both

$$
\rho_+=\frac{I_4+\epsilon D}{4},\qquad
\rho_-=\frac{I_4-\epsilon D}{4}
$$

are positive semidefinite and have trace one. Lean also proves that they differ.

## Why the radius works

For either sign and any vector $x$, Cauchy–Schwarz and the operator-norm bound give

$$
\left|\operatorname{Re}\langle\epsilon D x,x\rangle\right|
\leq \epsilon\,\|D\|_2\,\|x\|^2
\leq\|x\|^2.
$$

Thus $\langle x,(I_4\pm\epsilon D)x\rangle\geq0$. Hermiticity supplies the other part of the positive-semidefinite condition. The nonzero assumption makes $\|D\|_2$ positive and the reciprocal meaningful. Tracelessness is used only for trace one: $\operatorname{tr}(I_4\pm\epsilon D)/4=(4\pm0)/4=1$. Positive $\epsilon$ and nonzero $D$ make the two states distinct.

This establishes the physical neighborhood asserted at paper line 72 for an **arbitrary** Hermitian direction. It does not identify a particular measurement null direction; the readout-kernel theorems handle that separate condition.

**Lean source:** `Continuance/SpinReadout/HermitianRadius.lean` · **Verified claim record:** `PUB05/HERMITIAN-POSITIVITY-RADIUS` in `claim-registry.json` · **Full proof receipt:** `verification/current-proof-receipt.json`.
