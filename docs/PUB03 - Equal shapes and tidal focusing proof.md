# PUB03 — equal shapes and distinct tidal focusing

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 6.1 — Equal shapes, distinct tidal focusing|Proposition 6.1]].
**Formal status:** Lean checked for the explicit three-dimensional family on the region where $s(t)>0$.

## Exact family

For real constants $\alpha$ and $\omega$, put

$$s(t)=1+\alpha t>0,\qquad
\theta(t)=\frac{\omega t}{s(t)},\qquad
X(t)=s(t)R_z(\theta(t)),$$

where $R_z$ is the ordinary $3\times3$ rotation about the third axis. Let

$$J=\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix},\qquad
P=\operatorname{diag}(1,1,0).$$

The proposition states that the actual velocity $V=X'$ and acceleration satisfy $V'=-TX$, with a **constant** skew record $W=X^TV-V^TX=2\omega J$ and a symmetric tide

$$T(t)=\frac{\omega^2}{s(t)^4}P.$$

## Checked proof

### 1. Differentiate the exact rotation

Lean expands the nine entries of $R_z$ and checks $R_z^TR_z=I$, $J^T=-J$, $J^2=-P$, $JR_z=R_zJ$, and $R_z^TJR_z=J$. Entrywise trigonometric differentiation gives $dR_z(\phi)/d\phi=JR_z(\phi)$.

The source angle has derivative $\theta'=\omega/s^2$. The product and chain rules therefore give the actual velocity

$$V(t)=\alpha R_z(\theta(t))+\frac{\omega}{s(t)}JR_z(\theta(t)).$$

These are Lean `HasDerivAt` statements at every time where $s\ne0$, and hence at every admitted time with $s>0$.

### 2. Derive the common distance history and conserved record

Orthogonality gives $G=X^TX=s^2I_3$ for **every** $\omega$. The proved velocity and $R_z^TJR_z=J$ give

$$X^TV=\alpha s I_3+\omega J,\qquad
V^TX=\alpha s I_3-\omega J,$$

so $W=2\omega J$ at every admitted time. The record is therefore constant; it was not assigned separately from the motion.

Lean also differentiates the common Gram history entrywise and obtains the paper's displayed values

$$H=G'=2\alpha s I_3,\qquad K=H'=2\alpha^2 I_3.$$

For $s>0$, $G$ is positive definite.

### 3. Check the Jacobi acceleration

The coefficient $\omega/s$ differentiates to $-\alpha\omega/s^2$. Differentiating $V$ makes the two terms proportional to $JR_z$ cancel exactly. The remaining term is

$$V'=-\frac{\omega^2}{s^3}PR_z
   =-\left(\frac{\omega^2}{s^4}P\right)(sR_z)=-TX.$$

Lean checks this from the actual time-dependent $X,V$ by entrywise differentiation. It also checks $T^T=T$ and continuity of $T$ wherever $s>0$.

### 4. Separate shape from focusing

For $\omega=0$, the tide has zero trace. For any nonzero $\omega$ and $s>0$,

$$\operatorname{tr}T=\frac{2\omega^2}{s^4}>0,$$

while $G=s^2I_3$ is unchanged. Thus the same exact distance history admits different tidal focusing. This is an analytic model example, not a physical measurement.

## Lean correspondence and scope

| Source clause | Checked declarations |
| --- | --- |
| Explicit $R_z$, orthogonality and generator | `zRotation`, `z_rotation_orthogonal`, `z_generator_square`, `z_rotation_preserves_generator` |
| Actual $X'$, $V'$ and Jacobi equation | `spherical_position_hasDerivAt`, `spherical_velocity_hasDerivAt`, `spherical_acceleration_algebra`, `spherical_family_jacobi` |
| $G,H,K$ independent of $\omega$ | `spherical_gram_identity`, `spherical_gram_entry_deriv`, `spherical_gram_entry_second_deriv`, `spherical_gram_positive` |
| Constant $W$ and symmetric continuous $T$ | `spherical_skew_record`, `spherical_tide_symmetric`, `spherical_tide_continuousAt` |
| Same shape, unequal focusing | `spherical_tide_trace`, `spherical_equal_shape_distinct_trace` |

The proof uses the source condition $s(t)>0$. It establishes the Jacobi identities pointwise throughout that region, rather than asserting a global solution beyond the singular value $s=0$. All declarations are in `Continuance/TidalReconstruction/SphericalFamily.lean`; `verification/current-proof-receipt.json` records the full build, source binding and transitive axiom audit. Independent mathematical review, physical measurement validation and actual full-page Obsidian viewing remain open.

[[PUB03 - Proof Package|PUB03 package]] · [[PUB03 - Working PDF and build evidence|Working PDFs]] · [[Proof standard|Evidence labels]]
