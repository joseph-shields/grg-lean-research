# PUB03 — exact remaining motion ambiguity

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Corollary 3.3 — Exact remaining motion ambiguity|Corollary 3.3]].
**Formal status:** Lean checked under the stated mathematical model.

## Statement and model

Fix an entrywise $C^2$ positive-definite Gram history $G$ on a real interval $I$ containing at least two times. A compatible motion has a $C^2$ position matrix $X$, its actual velocity $V=X'$, and a continuous symmetric tide $T$ satisfying

$$X^TX=G, \qquad V'=-TX.$$

Included endpoints use within-interval derivatives. Two motions belong to the same class when one constant orthogonal matrix $O$ relates their positions throughout $I$: $Y(t)=OX(t)$ and $O^TO=1$.

These classes are in bijection with the real vector space of constant skew matrices. The class coordinate is the conserved record

$$W=X^TV-V^TX.$$

The dimension of this parameter space is $d(d-1)/2$; it is three when $d=3$.

## Checked proof

### 1. Define the conserved coordinate.

Transposition gives $W^T=-W$. [[PUB03 - Conserved motion pairing proof|Lemma 3.1]] proves that the record is constant on $I$, so its value at any chosen time identifies the same matrix.

### 2. Show the coordinate respects fixed axes.

If $Y=OX$ throughout $I$, uniqueness of the entrywise within-interval derivative gives $Y'=OX'$, including at admitted endpoints. Then

$$Y^TY'-Y'^TY=X^TO^TOX'-X'^TO^TOX=X^TX'-X'^TX.$$

Thus every motion class has a well-defined skew record.

### 3. Identify the complete fibres.

For any skew matrix $W$, positive definiteness supplies an initial factor $X_0$ with $X_0^TX_0=G(t_0)$. [[PUB03 - Complete inverse proof|Theorem 3.2]] constructs a compatible motion with exactly that record. Conversely, two compatible motions with equal records solve the same forced right-linear equation. The theorem's fixed-axis clause supplies one constant orthogonal left factor throughout $I$.

Every record is therefore attained, and two motions have equal records exactly when they belong to the same class. The checked quotient equivalence maps each class to its actual conserved record.

### 4. Give independent linear coordinates.

Over the reals, $W_{ii}=-W_{ii}$ forces $W_{ii}=0$, and $W_{ji}=-W_{ij}$. Each entry strictly above the diagonal is free. Conversely, any assignment of real values to those entries reconstructs a unique skew matrix by negating the reflected entries and setting the diagonal to zero.

This construction is a checked linear equivalence, so it preserves vector-space dimension.

### 5. Count the coordinates.

A strictly upper-triangular index is a pair $i<j$. There is one such pair for each unordered pair of distinct indices, giving

$$\dim_{\mathbb R}\{W:W^T=-W\}=\binom d2=\frac{d(d-1)}2.$$

The count applies to the compatible-motion classes in this exact Gram-history model. It does not identify classes with tidal spectra or establish an instrument-count bound.

## Lean correspondence

| Manuscript clause | Checked declarations |
| --- | --- |
| Compatible motion and skew vector space | `CompatibleJacobiMotion`, `skewRecordSpace`, `compatibleMotionSkewRecord` |
| Record independent of evaluation time | `compatible_motion_skew_record_independent_time` |
| Fixed-axis invariance, including actual velocities | `relative_motion_pairing_orthogonal_left`, `fixed_axes_preserve_initial_skew_record` |
| Equal-record fibres are exactly fixed-axis classes | `same_fixed_axes_iff_skew_record` |
| Every skew record is realized | `positive_gram_initial_factor_exists`, `compatible_motion_skew_record_surjective` |
| Quotient bijection and its actual record map | `compatibleMotionAxesSetoid`, `compatible_motion_classes_equiv_skew`, `compatible_motion_classes_equiv_skew_mk` |
| Linear coordinates and dimension | `skewRecordUpperEquiv`, `upper_skew_pair_card`, `skew_record_space_finrank` |

The formal source is in `Continuance/TidalReconstruction/MotionFibre.lean` and `SkewDimension.lean`. The registry binds the statement and all subclaims; `verification/current-proof-receipt.json` records the current build and transitive axiom audit. Independent mathematical review and physical measurement validation remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Complete inverse proof|Complete inverse]] · [[Proof standard|Evidence labels]]
