# PUB03 — sharp trace minimum

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 5.1 — Sharp trace minimum|Theorem 5.1]].
**Formal status:** Lean checked for every clause of the numbered theorem under the manuscript's admitted model.

## Statement and scope

Let $G$ be an entrywise $C^2$, positive-definite Gram history on the admitted non-singleton interval. Set $H=G'$ and $K=G''$, with within-interval derivatives at included endpoints. For a compatible Jacobi motion, $G=X^TX$, $X''=-TX$ with symmetric tide $T$, and the constant skew record is $W=X^TX'-X'^TX$. Define

$$B_W=\tfrac14(H-W)G^{-1}(H+W)-\tfrac12K,\qquad B_0=B_W\big|_{W=0}.$$

At each time the theorem states

$$\operatorname{tr}T-\operatorname{tr}(G^{-1}B_0)
=\tfrac14\lVert G^{-1/2}WG^{-1/2}\rVert_F^2\ge 0.$$

Equality holds exactly for $W=0$. One compatible zero-skew motion attains this minimum **at every time of the same interval**. If the matrix dimension is at least two, the tidal trace has no finite upper bound across the compatible motions with the same $G$.

## Checked proof

### 1. Reduce the physical trace to the material trace

[[PUB03 - Material tide and spectrum proof|Proposition 4.1]] gives $B_W=X^TTX$. Positive definiteness of $G=X^TX$ makes $X$ invertible and yields $XG^{-1}X^T=I$. Cyclicity of trace therefore gives $\operatorname{tr}T=\operatorname{tr}(G^{-1}B_W)$ for the actual compatible motion.

### 2. Cancel the terms linear in the skew record

Expanding $B_W-B_0$ produces $HG^{-1}W-WG^{-1}H-WG^{-1}W$, each multiplied by $1/4$. After left multiplication by $G^{-1}$, the first two terms have equal traces by cyclicity and cancel. Thus

$$\operatorname{tr}T-\operatorname{tr}(G^{-1}B_0)
=-\tfrac14\operatorname{tr}(G^{-1}WG^{-1}W).$$

The Lean identity `material_trace_difference` checks this without assuming that $H$ commutes with $G$ or $W$.

### 3. Prove the sign and equality condition

The canonical positive inverse square root $R=G^{-1/2}$ has $R^T=R$, $R^2=G^{-1}$ and is invertible. Hence $J=RWR$ is skew-symmetric. Trace cyclicity converts the final term above to $-\operatorname{tr}(J^2)$. Since $J^T=-J$,

$$-\operatorname{tr}(J^2)=\operatorname{tr}(J^TJ)
=\sum_{i,j}J_{ij}^{,2}=\lVert J\rVert_F^2.$$

The square is nonnegative and vanishes precisely when $J=0$. Invertibility of $R$ makes $J=0$ equivalent to $W=0$. Lean proves the trace identity, nonnegativity and this exact equality condition for every admitted motion and every admitted time, including included interval endpoints.

### 4. Show the minimum is attained throughout the interval

The checked complete inverse realizes **every** constant skew record under the source hypotheses. Applying it to $W=0$ constructs one compatible Jacobi motion. Its record remains zero throughout the interval, so the pointwise equality from Step 3 holds for the same motion at every time.

### 5. Show there is no pointwise upper bound in dimension at least two

A matrix of dimension at least two has a nonzero skew record $W_*$, constructed explicitly from one upper-triangular entry. For each scalar $c$, the complete inverse realizes $cW_*$. At a fixed time the Frobenius contribution is $c^2\lVert G^{-1/2}W_*G^{-1/2}\rVert_F^2/4$, whose coefficient is strictly positive. Lean proves that a suitable real $c$ exceeds any proposed finite trace bound and supplies the corresponding compatible motion. This is a pointwise statement about the admitted family; it assumes no Einstein–matter, energy or preparation constraint beyond the source model.

## Lean correspondence

| Manuscript clause | Checked declarations |
| --- | --- |
| Material trace and cancellation | `trace_tide_eq_inverse_gram_material`, `material_trace_difference` |
| Canonical whitening and Frobenius sign | `whitened_skew_trace`, `frobenius_norm_squared_nonneg` |
| Equality iff zero skew | `whitened_skew_norm_zero_iff`, `compatible_motion_sharp_trace_pointwise` |
| One zero-skew motion on the interval | `zero_skew_motion_attains_trace_minimum` |
| No upper bound for dimension at least two | `nonzero_skew_record_of_two_le`, `frobenius_norm_squared_smul`, `positive_quadratic_unbounded`, `compatible_motion_trace_no_upper_bound` |

All declarations are in `Continuance/TidalReconstruction/TraceMinimum.lean`; `verification/current-proof-receipt.json` records the full build, source-statement binding and transitive axiom audit. This proof establishes an exact mathematical result for the stated idealized model. Independent mathematical review, physical measurement validation and actual full-page Obsidian viewing remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Working PDF and build evidence|Working PDFs]] · [[Proof standard|Evidence labels]]
