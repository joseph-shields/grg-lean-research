# PUB03 — constant basis, ruler and clock covariance

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 4.2 — Constant basis and scale covariance|Proposition 4.2]].
**Formal status:** Lean checked under the stated mathematical model. The exact source statement and all clauses are bound in the claim registry.

## Statement and data

Let $G$ be an entrywise $C^2$, positive-definite Gram history on the admitted non-singleton interval. A compatible Jacobi motion has $G=X^TX$, velocity $V=X'$, symmetric tide $T$, equation $V'=-TX$, and constant skew record $W=X^TV-V^TX$. Put $H=G'$ and $K=G''$, with within-interval derivatives at included endpoints, and

$$B_W=\tfrac14(H-W)G^{-1}(H+W)-\tfrac12K.$$

The proposition concerns three **constant** conversions. An invertible material basis $S$ sends $X$ to $XS$. A positive ruler factor $\ell$ sends $X$ to $\ell X$. A positive clock factor $b$ writes the same history at $\tau=bt$. The last conversion changes tidal eigenvalues by $b^{-2}$.

## Checked proof

### 1. Constant material basis

Set $X_S=XS$, $V_S=VS$ and $G_S=S^TGS$. Because $S$ is constant, Lean derives $X_S'=V_S$ and $V_S'=-TX_S$ from the actual motion. Entrywise $C^2$ regularity, positive definiteness of $G_S$, and the compatible-motion fields are retained. The canonical derivatives and conserved record obey

$$H_S=S^THS,\qquad K_S=S^TKS,\qquad W_S=S^TWS.$$

The proof of $H_S$ and $K_S$ identifies the actual within-interval derivatives, including at admitted endpoints. It does not insert transformed derivatives as independent assumptions.

### 2. Material formula and complete spectrum

The nonsingular inverse of $S^TGS$ is $S^{-1}G^{-1}(S^T)^{-1}$. Substituting the transformed $G,H,K,W$ in the explicit material formula and cancelling these inverse factors gives

$$B_{W,S}=S^TB_WS.$$

The checked material identity [[PUB03 - Material tide and spectrum proof|from Proposition 4.1]] identifies $B_W=X^TTX$. Thus $B_{W,S}=(XS)^TT(XS)$. Its generalized characteristic polynomial has the same roots as $\chi_T$, **including algebraic multiplicities**. The tide is the same physical matrix under this material coordinate change.

A general $S$ is an algebraic change of connecting-vector coordinates. The proof does not require it to be a physically performed relabelling of probes.

### 3. Common ruler

Take $S=\ell I$ with $\ell>0$. Lean proves this basis is invertible, and $S^TMS=\ell^2M$ for every material matrix $M$. Applying the complete basis result gives $G,H,K,W,B_W\mapsto\ell^2(G,H,K,W,B_W)$ while the full tidal root multiset stays fixed. The explicit material formula's ruler scaling is also checked directly.

### 4. Clock reparameterization

Define $I_b=\{\tau: \tau/b\in I\}$ and $s=\tau/b$. Lean checks that $I_b$ retains the non-singleton interval property and that the rescaled positive Gram history remains $C^2$. The rescaled compatible motion is

$$X_b(\tau)=X(s),\qquad V_b(\tau)=b^{-1}V(s),\qquad T_b(\tau)=b^{-2}T(s).$$

The within-interval chain rule gives $H_b(\tau)=b^{-1}H(s)$ and $K_b(\tau)=b^{-2}K(s)$, including included endpoints. Its actual constant skew record is $W_b=b^{-1}W$. Substitution into the explicit formula gives $B_{W,b}(\tau)=b^{-2}B_W(s)$.

### 5. Scale every eigenvalue with multiplicity

For any nonzero scalar $r$, Lean proves at the **polynomial** level that scaling the material matrix by $r$ while retaining $G$ rescales the generalized characteristic parameter. It then uses the polynomial root-multiset theorem to obtain

$$\operatorname{roots}p_{rB_W,G}
=\operatorname{map}(\lambda\mapsto r\lambda,\operatorname{roots}p_{B_W,G}),$$

with multiplicity. Taking $r=b^{-2}$ and Proposition 4.1's exact root equality proves that every tidal eigenvalue of the clock-converted motion is $b^{-2}$ times its original value. This is an exact finite-dimensional result for the stated model.

## Lean correspondence and limits

| Source clause | Checked declarations |
| --- | --- |
| Basis preserves the admitted model | `entrywise_C2_basis_congruence`, `positive_gram_basis_congruence`, `compatibleMotionInBasis`, `compatible_motion_basis_admitted` |
| Actual $G,H,K,W,B_W$ congruence and spectrum | `canonical_gram_derivatives_basis`, `relative_motion_pairing_basis`, `material_form_basis_covariance`, `compatible_motion_material_basis_covariance` |
| Ruler factor and unchanged spectrum | `ruler_basis_congruence`, `ruler_basis_isUnit`, `compatible_motion_ruler_covariance` |
| Clock interval, derivatives, record and compatible motion | `clock_interval_source_shape`, `canonical_gram_derivatives_clock`, `relative_motion_pairing_clock`, `compatibleMotionInClock`, `compatible_motion_clock_admitted` |
| Clock material and full spectral scaling | `material_form_clock_scale`, `material_pencil_uniform_scale`, `compatible_motion_clock_covariance` |

All declarations are in `Continuance/TidalReconstruction/Covariance.lean`; `verification/current-proof-receipt.json` records the full build, statement binding and transitive axiom audit. This proof establishes mathematical covariance within the manuscript's idealized model. Independent mathematical review, physical measurement validation and actual full-page Obsidian viewing remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Supporting claims and evidence|Whitening support]] · [[Proof standard|Evidence labels]]
