# PUB03 — complete shape-and-motion inverse

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 3.2 — Complete inverse from shape and a constant skew record|Theorem 3.2]].
**Formal status:** Lean checked under the displayed interval and shape model. This is a mathematical result; it does not certify a physical distance-measurement pipeline.

## Statement and data

Let $I$ be a real interval with at least two times and let $t_0$ belong
to $I$. The supplied Gram history $G(t)$ is positive definite and
entrywise $C^2$. Write $H=G'$ and $K=H'$, with derivatives taken from
within $I$ at an included endpoint. Choose a constant skew matrix $W$
and an initial matrix $X_0$ with $X_0^TX_0=G(t_0)$. Define

$$A(t)=\tfrac12 G(t)^{-1}(H(t)+W), \qquad X'(t)=X(t)A(t), \qquad X(t₀)=X₀.$$

The conclusion is a unique $C^2$ lift $X$ on $I$. It has $X^TX=G$,
is invertible, has skew record $X^TX'-X'^TX=W$, and defines a
continuous symmetric tide $T=-X''X^{-1}$ satisfying $X''=-TX$.
Every compatible invertible Jacobi motion arises from its own constant
$W$. For fixed $G$ and $W$, two initial square roots differ throughout
$I$ by one constant orthogonal left factor.

## Checked proof

### 1. Bind the shape data.

A non-singleton interval has unique within-interval derivatives. Entrywise C² regularity gives continuous G, H and K and the exact matrix derivatives G′=H and H′=K. Positive definiteness gives symmetry and a nonzero determinant at every time. Differentiating equal off-diagonal entries shows H is symmetric.

### 2. Differentiate the forced coefficient.

The determinant is a finite sum of products of entries. Each adjugate entry is another such determinant with one constant row. The inverse-entry identity $(G^{-1})_{ij}=(det G)^{-1}(adj G)_{ij}$ therefore makes G⁻¹ entrywise C¹. Since H is C¹, A is C¹. This proof stays in the entrywise matrix topology used by the ODE construction.

### 3. Construct the lift and its acceleration.

Compatible compact solutions of X′=XA assemble on the entire order-connected interval, including one-sided derivatives at included endpoints. Compact uniqueness gives one solution from X₀. The matrix product rule gives

$$X''=(XA)A+XA'.$$

The right-hand side is continuous. The within-interval C² criterion then proves every entry of X is C².

### 4. Recover both observable channels.

For $D=X^TX$, differentiation gives $D'=A^TD+DA$. The coefficient
identities give $G'=A^TG+GA$ and $GA-A^TG=W$. Forward and backward
compact uniqueness from $D(t_0)=G(t_0)$ gives $D=G$ at every time of
$I$. Positive-definite $D$ makes $X$ invertible. Substituting $X'=XA$
into the skew pairing gives $X^TX'-X'^TX=W$.

### 5. Recover the tide.

Constancy of $W$ and the two checked derivatives of $X$ imply
$X^TX''=X''^TX$. Invertibility transfers this symmetry to
$T=-X''X^{-1}$. Continuity of $X''$ and $X^{-1}$ makes $T$
continuous. Matrix inverse identities give $X''=-TX$.

### 6. Prove the converse.

A compatible Jacobi motion has constant skew pairing by Lemma 3.1.
Differentiating its Gram identity yields $H=X^TX'+X'^TX$. Adding the
measured skew identity gives $X^TX'=(H+W)/2$, so invertibility forces
$X'=XA$. The checked interval uniqueness theorem makes that motion
equal to the reconstructed lift with the same initial matrix.

### 7. Fix the axis ambiguity.

If $X_0$ and $Y_0$ have the same Gram matrix, $O=Y_0X_0^{-1}$
satisfies $O^TO=I$. The motion $OX$ solves the same right-linear
equation as $Y$ and has the same initial value. Interval uniqueness
proves $Y(t)=OX(t)$ for every $t$ in $I$.

## Lean correspondence

| Manuscript clause | Principal checked declarations |
| --- | --- |
| C² shape and endpoint data | `canonical_gram_data_of_entrywise_C2`, `gram_history_second_data_of_entrywise_C2` |
| C¹ inverse and forced coefficient | `matrix_det_contDiffOn_of_entries`, `matrix_adjugate_entry_contDiffOn_of_entries`, `matrix_inverse_entry_contDiffOn_of_entries`, `shape_lift_coefficient_C1_data_of_entrywise_C2` |
| Unique first-order solution | `shape_lift_exists_on_ordConnected_of_entrywise_C2`, `shape_lift_unique_on_ordConnected_of_entrywise_C2` |
| Lift C² and acceleration | `right_linear_ode_C2_of_C1_coefficient`, `shape_lift_C2_of_entrywise_C2` |
| Global Gram, invertibility and prescribed W | `shape_lift_exists_with_observables_of_entrywise_C2` |
| Continuous symmetric tide and Jacobi equation | `shape_lift_tide_of_entrywise_C2`, `reconstructed_tide_continuous_symmetric` |
| Complete forward package | `complete_shape_skew_inverse_forward` |
| Jacobi converse | `jacobi_motion_equals_reconstructed_lift` |
| Constant orthogonal left factor | `shape_lift_fixed_orthogonal_factor_of_entrywise_C2` |

Formal source files are under `Continuance/TidalReconstruction/`; the named declarations are indexed in `claim-registry.json`. The current build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`. The theorem status applies to the working manuscript's stated mathematical data class. Independent specialist review, actual Obsidian full-page visual QA and physical measurement validation remain separate work.

[[PUB03 - Conserved motion pairing proof|Conserved pairing]] · [[PUB03 - Proof Package|PUB03 package]] · [[Proof standard|Evidence labels]]
