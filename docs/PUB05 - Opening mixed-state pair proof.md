# PUB05 — opening mixed-state pair

**Source:** current working paper 0.1c, lines 24–39 and Figure 1. **Status:** Lean checked as supporting claim `PUB05/OPENING-MIXED-PAIR`; all 241 saved plotted rows pass a separate finite calculation check.

[[PUB05 - Proof Package|Numbered proofs]] · [[PUB05 - Supporting claims and evidence|Supporting claims]] · [[PUB05 - Unnumbered assertions inventory|Source-line inventory]]

## What the example says

The paper uses two states with the exact coefficient $\epsilon=1/5$:

$$
\rho_\pm=\tfrac14\bigl[I_4\pm\tfrac15(X\otimes X+Y\otimes Y-Z\otimes Z)\bigr].
$$

Both are positive with trace one and zero first- and second-spin Bloch vectors. They are distinct because their $T_{xx}$ correlations have opposite signs. The first three preparations (identity and positive quarter-turns about $x,y$) produce the **zero full first-spin vector at every exchange phase**. The $z$ quarter-turn gives

$$
a_{+}(\tau)=(0,0,\tfrac15\sin\tau),\qquad
a_{-}(\tau)=(0,0,-\tfrac15\sin\tau).
$$

These statements concern separately prepared copies of the unknown state under the paper's specified exchange Hamiltonian and first-spin gates. They are theoretical ensemble means.

## Why the states are physical

`OpeningPair.lean` identifies both explicit Pauli expressions with their real Bloch-coordinate density matrices. It rewrites four times each state as a positive sum. For the plus state the sum is

$$
\tfrac25 I_4+\tfrac15(I_4+X\otimes X)
+\tfrac15(I_4+Y\otimes Y)+\tfrac15(I_4-Z\otimes Z).
$$

The minus state reverses the three Pauli-pair signs. Each $I_4\pm\sigma_i\otimes\sigma_i$ is positive semidefinite by the previously checked Pauli-pair projector theorem; all coefficients are nonnegative. Lean checks the exact matrix equality and both trace-one identities. The vanishing local Bloch coefficients give maximally mixed individual spins.

## Why the histories have these values

Lean multiplies the two exact correlation matrices by each active quarter-turn rotation and evaluates the oriented antisymmetric correlation. The identity, $x$ and $y$ cases are zero; the $z$ cases are $(0,0,\pm1/5)$. The checked free-history equation multiplies those vectors by $\sin\tau$ because both marginal vectors vanish.

`opening_pair_physical_histories` then invokes the checked unitary preparation bridge for the identity and the three concrete two-by-two quarter-turn gates. It concludes all eight **physical first-spin vector histories**, rather than assuming the Bloch rotations are realizable. The theorem relies on the stated ideal unitary model; apparatus realization and calibration are separate physical inputs.

## Figure 1 data

The source figure registry binds `data/hidden_pair.csv`, its generator and the rendered image hashes. `tools/check_pub05_opening_figure.py` checks all 241 saved phase rows against zero first-three norms and $\pm\sin(\tau)/5$. The largest absolute deviation is recorded in `verification/computations/PUB05-opening-pair-figure.json`, with tolerance $2\times10^{-15}$. This finite floating-point check ties the **calculated illustration** to the Lean-proved analytic formula; it is not observational validation.

**Lean source:** `Continuance/SpinReadout/OpeningPair.lean` · **Full proof receipt:** `verification/current-proof-receipt.json` · **Figure receipt:** `verification/computations/PUB05-opening-pair-figure.json`.
