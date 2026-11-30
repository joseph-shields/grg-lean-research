# PUB03 — covariance proof progress

**Historical partial checkpoint, 12 October 2026.** Proposition 4.2 is now Lean checked under the working model. See the [[PUB03 - Covariance proof|current complete proof]]. The status and open clauses below record the earlier checkpoint.

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 4.2 — Constant basis and scale covariance|Proposition 4.2]].
**Formal status:** Partial. The checked algebra below does not yet prove the entire numbered statement.

## What Lean checks

For a constant invertible material basis $S$, define $M_S=S^TMS$. Lean checks directly that $(XS)^T(XS)=G_S$ and $(XS)^TT(XS)=(X^TTX)_S$. It also checks the derivative rule $(XS)'=X'S$, the corresponding rule for any second derivative, and the skew pairing $W_S=S^TWS$. These within-interval derivative rules include admitted endpoints. It checks the explicit material formula

$$B_W=\tfrac14(H-W)G^{-1}(H+W)-\tfrac12K$$

under simultaneous congruence of $G,H,K,W$. Matrix inverse cancellation gives $B_{W,S}=S^TB_WS$. The generalized characteristic roots of the relabelled pair agree with the tide's roots, including algebraic multiplicities.

For a constant ruler $\ell>0$, the basis $S=\ell I$ gives $M_S=\ell^2M$. The explicit material formula scales by $\ell^2$ when $G,H,K,W$ do. These statements hold for any positive-definite $G$; the Lean algebraic lemmas accept every nonzero $\ell$ where positivity is unnecessary.

For a clock factor $b>0$, Lean checks the material-form identity with fixed $G$, $H$ and $W$ scaled by $b^{-1}$, and $K$ scaled by $b^{-2}$:

$$B'_W=b^{-2}B_W.$$

## Still required for the whole proposition

The relabelled derivative rules still need a source-level wrapper using the canonical $H=G'$ and $K=G''$ for the actual $C^2$ motion. Clock reparameterization needs its derivative chain rules on the transformed interval. The clock result must also map the entire generalized eigenvalue multiset by $\lambda\mapsto b^{-2}\lambda$, retaining multiplicity. Until those links are Lean checked, Proposition 4.2 remains partial.

The code is `Continuance/TidalReconstruction/Covariance.lean`. The registry lists ten checked declarations and the open subclaims separately. [[PUB03 - Supporting claims and evidence|Whitening support]] · [[PUB03 - Material tide and spectrum proof|Material tide]] · [[PUB03 - Proof Package|PUB03 package]].
