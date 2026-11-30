# PUB03 — simultaneous-data spectral bound

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Theorem 8.2 — Simultaneous-data spectral bound|Theorem 8.2]].
**Formal status:** Lean checked. Gram positivity, conditioning, the material-form budget, the inverse-root budget and the ordered spectral inequality follow from the stated hypotheses. Independent specialist review remains open.

## Data and error budgets

At a fixed time, let $G$ be a positive-definite Gram matrix. Its least eigenvalue is $\mu>0$. Let the symmetric error $E_0$ satisfy $\|E_0\|\leq\epsilon_0<\mu$, and write $\widetilde G=G+E_0$ and $\nu=\mu-\epsilon_0>0$. The norm is the Euclidean operator norm. The paper also allows errors in $H$, $K$ and the skew record $W$; those errors enter the material-form budget below.

## Checked: the perturbed Gram stays positive

The ordered eigenvalue inequality already checked for real symmetric matrices gives, for every index $i$,

$$|\lambda_i(\widetilde G)-\lambda_i(G)|\leq\|E_0\|.$$

Every eigenvalue of $G$ is at least $\mu$, so every eigenvalue of $\widetilde G$ is at least $\mu-\epsilon_0=\nu>0$. Lean derives positive definiteness from this bound. It then uses the positive spectrum of $\widetilde G$ to prove

$$\|\widetilde G^{-1}\|\leq\frac1\nu.$$

The proof takes $\mu$ from the actual least eigenvalue of $G$. It does not replace it by a freely chosen lower-bound parameter.

## Checked: the inverse changes by at most the resolvent bound

Both matrices are invertible, and Lean checks the exact identity

$$\widetilde G^{-1}-G^{-1}=-\widetilde G^{-1}E_0G^{-1}.$$

The original inverse obeys $\|G^{-1}\|\leq1/\mu$. Submultiplicativity therefore gives the manuscript's bound

$$\|\widetilde G^{-1}-G^{-1}\|
 \leq\frac{\epsilon_0}{\mu\nu}.$$

These statements are in `Continuance/TidalReconstruction/JointBounds.lean` as `gram_posDef_of_norm_error_lt_least_eigenvalue`, `perturbed_gram_eigenvalues_ge`, `perturbed_gram_inverse_norm_le`, and `perturbed_gram_inverse_difference_norm_le`. Lean checks each theorem; the proof audit lists its transitive axioms.

## Checked: simultaneous material-form error

Put $M=H+W$, $\Delta M=E_1+E_W$, $a=\|M\|$ and $\eta=\epsilon_1+\epsilon_W$. Lean uses the symmetric and skew input hypotheses to check the exact identity

$$\widetilde B-B_W=\tfrac14\bigl[(M+\Delta M)^T\widetilde G^{-1}(M+\Delta M)-M^TG^{-1}M\bigr]-\tfrac12 E_2.$$

The quadratic bracket splits into four terms: $M^T\widetilde G^{-1}\Delta M$, $\Delta M^T\widetilde G^{-1}M$, $\Delta M^T\widetilde G^{-1}\Delta M$ and $M^T(\widetilde G^{-1}-G^{-1})M$. Triangle inequality, $\|\Delta M\|\leq\eta$, and the checked Gram bounds give the exact manuscript budget

$$\|\widetilde B-B_W\|\leq d_B=
\tfrac14\left[\frac{2a\eta+\eta^2}{\nu}+
\frac{a^2\epsilon_0}{\mu\nu}\right]+\frac{\epsilon_2}{2}.$$

The general quadratic expansion, source-form identity, unbudgeted norm estimate and full budgeted result are separate checked declarations in `JointBounds.lean`; the last is `simultaneous_material_form_difference_norm_le`.

## Checked: the square-root and inverse-root budgets

Let $S=G^{1/2}$, $\widetilde S=\widetilde G^{1/2}$ and $D=\widetilde S-S$. Lean checks the exact Sylvester identity

$$\widetilde S D+DS=E_0.$$

Both square roots are real symmetric. Choose a unit eigenvector $v$ of $D$ with eigenvalue $\delta$ such that $|\delta|=\|D\|$. Applying its quadratic form to the Sylvester identity gives

$$v^TE_0v=\delta\bigl(v^T\widetilde Sv+v^TSv\bigr).$$

The positive square roots satisfy $S\succeq\sqrt\mu I$ and $\widetilde S\succeq\sqrt{\widetilde\mu}I$, where $\widetilde\mu=\lambda_{\min}(\widetilde G)\geq\nu$. Since $|v^TE_0v|\leq\|E_0\|$, the sharp estimate follows:

$$\|D\|\leq\frac{\|E_0\|}{\sqrt\mu+\sqrt{\widetilde\mu}}
\leq\frac{\epsilon_0}{\sqrt\mu+\sqrt\nu}.$$

The Lean proof obtains the extremal vector from the self-adjoint operator's real spectrum, proves both quadratic lower bounds through spectral order, and applies this argument directly. This finite-dimensional argument yields the same constant as the source proof's convergent integral. The checked inverse identity $\widetilde J-J=-\widetilde S^{-1}DS^{-1}$ and Gram conditioning bounds then give

$$\|\widetilde J-J\|\leq d_J=
\frac{\epsilon_0}{\sqrt\mu\sqrt\nu(\sqrt\mu+\sqrt\nu)}.$$

`positive_gram_sqrt_difference_norm_le_budget` proves the square-root estimate; `inverse_root_difference_norm_le` proves $d_J$ without an extra premise. Lean checks the source's final three-term whitening expansion and proves the inequality for **every ordered eigenvalue**, including repeated ones:

$$|\widetilde\lambda_i-\lambda_i|\leq\frac{d_B}{\nu}
 +\|B_W\|d_J\left(\frac1{\sqrt\mu}+\frac1{\sqrt\nu}\right).$$

This is `simultaneous_ordered_tidal_eigenvalues_le`. `simultaneous_max_ordered_tidal_eigenvalue_error_le` then checks the source's displayed maximum over the finite index set. The earlier conditional theorem remains available as an intermediate step.

## Scope of the result

The proof is deterministic, for finite real matrices with the source's symmetry, skew symmetry, positivity and operator-norm error hypotheses. Supplied computational methods 24–25 are finite supporting checks, not the proof. Applying the error budgets to measurements requires an independently justified measurement and differentiation model; the theorem does not provide a statistical confidence interval.

[[PUB03 - Proof Package|PUB03 package]] · [[Proof standard|Evidence labels]]
