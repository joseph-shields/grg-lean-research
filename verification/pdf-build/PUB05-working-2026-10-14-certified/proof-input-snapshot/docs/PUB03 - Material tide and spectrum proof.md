# PUB03 — material tide and spectrum

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 4.1 — Material tidal form|Proposition 4.1]].
**Formal status:** Lean checked under the stated mathematical model.

## Statement and data

Fix the admitted real interval and an entrywise $C^2$ positive-definite Gram history $G$. Write $H=G'$ and $K=G''$, using within-interval derivatives at included endpoints. A compatible motion has position $X$, actual velocity $V=X'$, and continuous symmetric tide $T$ with $V'=-TX$. Its constant skew record is $W=X^TV-V^TX$.

Define the material tidal matrix

$$B_W=\frac14(H-W)G^{-1}(H+W)-\frac12K.$$

The proposition states that $B_W=X^TTX$. The generalized eigenvalues of $(B_W,G)$ are exactly the eigenvalues of $T$, including repeated eigenvalues with their algebraic multiplicities.

## Checked proof

### 1. Recover the velocity quadratic.

Differentiating the exact Gram identity gives $H=X^TV+V^TX$. Adding the skew identity gives $X^TV=(H+W)/2$. Positive definiteness makes $X$ invertible, and [[PUB03 - Complete inverse proof|the checked inverse algebra]] forces $V=\tfrac12XG^{-1}(H+W)$. Consequently,

$$V^TV=\frac14(H-W)G^{-1}(H+W).$$

This is derived from the actual motion and data; it is not an extra input identity.

### 2. Differentiate the Gram identity twice.

The entrywise product and sum rules give

$$K=X''^TX+2V^TV+X^TX''.$$

Substitute $X''=-TX$ and $T^T=T$:

$$K=2V^TV-2X^TTX.$$

Rearrangement and Step 1 give $B_W=X^TTX$. Transposition of that identity proves $B_W$ is symmetric. These derivative identities hold throughout the interval, including its admitted endpoints.

### 3. Prove the characteristic-polynomial identity.

For a scalar parameter $\lambda$,

$$\lambda G-B_W=X^T(\lambda I-T)X.$$

Lean proves the same matrix identity over the entire polynomial ring $\mathbb R[\lambda]$. Taking determinants gives

$$p_{B_W,G}(\lambda):=\det(\lambda G-B_W)=\det(G)\,\chi_T(\lambda).$$

Here $\chi_T$ is the ordinary characteristic polynomial of $T$. The factor $\det(G)$ is strictly positive. The manuscript writes $B_W-\lambda G$; its determinant differs by the nonzero constant $(-1)^d$, which is also checked.

### 4. Retain every eigenvalue and its multiplicity.

Multiplication by a nonzero constant leaves a polynomial's full root multiset unchanged. Thus $p_{B_W,G}$ and $\chi_T$ have the same roots with the same algebraic multiplicities. The real symmetric spectral theorem checks that $\chi_T$ has all $d$ eigenvalues as real roots, counted with multiplicity. This completes the generalized-spectrum claim.

## Lean correspondence

| Manuscript clause | Checked declarations |
| --- | --- |
| Material formula | `materialTidalForm` |
| Forced velocity quadratic | `forced_velocity_gram_material_term` |
| Actual second Gram derivative and Jacobi substitution | `second_gram_derivative_of_motion`, `jacobi_second_gram_algebra` |
| Source-level material identity and symmetry | `material_tidal_form_of_compatible_motion`, `material_tide_congruence_symmetric` |
| Matrix and polynomial congruence | `material_pencil_congruence`, `material_pencil_polynomial_matrix`, `material_pencil_polynomial_eq` |
| Multiplicities and all real symmetric eigenvalues | `material_pencil_roots_with_multiplicity`, `symmetric_tide_characteristic_roots_card` |
| Manuscript sign convention | `source_material_pencil_sign`, `source_material_pencil_roots` |
| Complete source-level proposition | `compatible_motion_material_pencil` |

The source is `Continuance/TidalReconstruction/MaterialPencil.lean`. The registry binds the numbered statement and subclaims; `verification/current-proof-receipt.json` records the build and transitive axiom audit. The [[PUB03 - Supporting claims and evidence|unnumbered inverse-square-root representation]] following the manuscript proof has a separate Lean checked source binding. Independent specialist review and physical measurement validation remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Complete inverse proof|Complete inverse]] · [[PUB03 - Motion ambiguity proof|Motion classes]] · [[Proof standard|Evidence labels]]
