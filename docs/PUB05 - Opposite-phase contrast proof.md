# PUB05 — opposite-phase contrast

**Source:** working paper equation labelled `eq:phasecontrast`, lines 254–258. **Formal status:** Lean checked as the registered supporting claim `PUB05/OPPOSITE-PHASE-CONTRAST`.

## What the optional measurements give

For one fixed first-spin preparation $R$ and the same input state, record the first-spin vector at exchange phases $\pi/2$ and $3\pi/2$. The prepared-history formula has the same marginal term at both phases, while the oriented-correlation term changes sign. Hence every vector component satisfies

$$
\frac{a_R(\pi/2)-a_R(3\pi/2)}{2}=\mathfrak c(RT).
$$

The result is exact for the declared Bloch-coordinate model. The physical unitary-to-history bridge is proved separately in [[PUB05 - Four pre-rotations proof|the preparation proof]]. An opposite-phase estimate needs additional independent copies and a longer coherent evolution. This theorem does not give its noise covariance or claim an experimental implementation.

## Kernel proof

`Continuance/SpinReadout/PhaseContrast.lean` proves `prepared_opposite_phase_contrast` for every real preparation matrix $R$, marginal vectors $a,b$, correlation matrix $T$ and output component. It evaluates sine and cosine at $3\pi/2$ exactly, expands the previously checked `preparedHistory`, and cancels the equal marginal terms. The full verifier audits the declaration's transitive axioms and source binding.

[[PUB05 - Supporting claims and evidence|Supporting claim map]] · [[PUB05 - Proof Package|PUB05 package]]
