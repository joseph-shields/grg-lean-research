# PUB05 — orthogonal-axis weakest-sensitivity optimum

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Corollary 6.2 — Orthogonal-axis weakest-sensitivity optimum|Corollary 6.2]].
**Formal status:** Lean checked for the source's fixed orthogonal $x,y,z$ preparation axes, allowing a separate real rotation angle on each axis. The input norm is Frobenius; the nine contrast outputs have unweighted Euclidean norm.

## Source map and least eigenvalue

For a symmetric remainder $S$, `orthogonalAxisContrastSq` adds the squared lengths of the three actual oriented-correlation contrast vectors after rotations by $\theta_x,\theta_y,\theta_z$. `orthogonal_axis_norm_formula` derives the full six-coordinate expression from the checked Rodrigues angle identity. `orthogonal_axis_gram_is_contrast_gram` proves the **bilinear** equality $\langle p,Gq\rangle_F=\langle Lp,Lq\rangle_2$, binding the explicit six-by-six `orthogonalAxisGram` to $L^*L$ under the stated norms. The matrix is real symmetric.

`orthogonalAxisLeastEigenvalue` is the infimum of the Euclidean Rayleigh quotient for this same Gram operator. Mathlib's finite-dimensional symmetric-operator theorem proves in `orthogonal_axis_least_is_eigenvalue` that the infimum is an eigenvalue. `orthogonal_axis_least_le_every_eigenvalue` proves it is no larger than any other eigenvalue. These declarations make “smallest eigenvalue” literal in the formal statement.

## Universal bound and attainment

Every diagonal trace-free remainder has the form $\operatorname{diag}(x,z,-x-z)$. Lean checks its squared output exactly:

$$\|L(S)\|_2^2=\frac{\sin^2\theta_x}{4}x^2+\frac{\sin^2\theta_y}{4}z^2+\frac{\sin^2\theta_z}{4}(-x-z)^2\leq\frac14\|S\|_F^2.$$

In particular, the fixed nonzero witness $\operatorname{diag}(1,-1,0)$ has Rayleigh quotient at most $1/4$ for **every** triple of angles. `orthogonal_axis_least_eigenvalue_le_quarter` transfers that witness bound to the actual least eigenvalue.

For a common angle $\theta$, `common_angle_euclidean_gap_identity` writes every Gram Rayleigh numerator above $\sin^2\theta/4$ times its denominator as two explicit nonnegative square terms. The same trace-free witness has equality, so `common_angle_least_eigenvalue_exact` proves the minimum is exactly $\sin^2\theta/4$. At $\theta=\pi/2$, `quarter_turn_least_eigenvalue_exact` gives $1/4$. `orthogonal_axis_weakest_sensitivity_optimum` bundles all three clauses of the frozen corollary.

The source's separately checked Proposition 6.1 provides the full common-angle eigenframe and multiplicities. Here the arbitrary-angle upper bound is proved through a nonzero witness and the finite-dimensional Rayleigh principle, without claiming an arbitrary-angle spectrum formula.

## Scope and evidence

The corollary optimizes the weakest squared sensitivity among rotations about the fixed mutually orthogonal source axes. It assumes the stated Frobenius input and equal weighting of the nine derived contrasts. It makes no claim about optimal shot allocation, raw-mean covariance or arbitrary control sequences. The trusted proof is `Continuance/SpinReadout/AngleOptimum.lean`; `claim-registry.json` binds it to the frozen manuscript and the current verification receipt. Independent specialist review and full-page Obsidian visual QA remain separate.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
