# PUB06 — nuisance removal, estimation and covariance

**Result:** [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 7.1 — Identifiability after nuisance removal|Proposition 7.1]].

**Status:** Partial. Lean checks the rank-five identifiability criterion, the actual orthogonal nuisance projector, the printed least-squares inverse and covariance under explicit centered whitening assumptions. The Gaussian chi-square residual **distribution** is still open.

## Identifiability and the actual projector

Write ideal data as $Dq+B\theta$, with unrestricted nuisance coefficients $\theta$ and five tensor coordinates $q$. Invertible whitening $L$ preserves equality of records. `nuisanceOrthogonalResidual` constructs $P$ as the orthogonal projection off the range of $LB$ in a finite-dimensional real inner-product data space. Lean proves $\ker P=\operatorname{im}(LB)$, $P^2=P$ and $P^T=P$. Therefore a tensor direction can be hidden by a nuisance exactly when $A=PLD$ has a kernel. `nuisance_identifiable_iff_orthogonal_residual_rank_five` turns this into the paper's $\operatorname{rank}A=5$ criterion. A separate exact witness shows that a nuisance design equal to $D$ destroys identifiability.

## The estimator is really $A^+$

At full column rank, `profileNormalEquiv` constructs the inverse of the actual normal operator $A^TA$. `profilePseudoInverse` is **defined** as $(A^TA)^{-1}A^T$. Lean proves it is a left inverse, satisfies the normal equation, leaves a residual orthogonal to every fitted column, and globally minimizes squared residual norm. `orthogonal_profile_least_squares_noisy_eq` applies $A^+PL$ to the measured data $Dq+B\theta+e$ and proves the exact identity

$$
\widehat q=q+A^+PLe.
$$

The estimate uses measured data and declared design/calibration maps; it does not use the unknown nuisance coefficient.

## Covariance and residual geometry

`FiniteNoiseCovariance` expresses the raw covariance operator $\Sigma$ by its bilinear second moments, and `FiniteCenteredNoise` states zero means. With invertible $L$ satisfying the source equation $L\Sigma L^T=I$, `finite_noise_whitening` proves that $Le$ has identity second moments. The projector is self-adjoint and satisfies $PA=A$. `orthogonal_profile_raw_covariance` then proves the profiled estimation error has zero mean and covariance operator $(A^TA)^{-1}$. This is the printed covariance matrix in any orthonormal five-coordinate frame. A genuine probability interpretation additionally uses normalized nonnegative weights; the finite-sum algebra does not need those unused hypotheses. The existence of a whitening factor from an arbitrary positive-definite $\Sigma$ is not separately constructed here: the proposition supplies $L$ with the whitening equation.

`combinedWhitenedDesign` is the actual stacked $[LD\ LB]$ map. Lean proves that the fitted residual for $Dq+B\theta+e$ is the orthogonal projection of $Le$ off its range. For $2N$ scalar readings, `combined_residual_dimension_two_n` proves the residual subspace has dimension $2N-\operatorname{rank}[LD\ LB]$.

## Remaining numbered clause

Under correctly specified Gaussian noise, the paper further states that the squared residual follows a chi-square law with that many degrees of freedom. Lean has the exact residual map and dimension, and Mathlib has multivariate standard Gaussian infrastructure, but this package does not yet prove the pushforward law through the orthogonal projection or identify it with a chi-square distribution. **Proposition 7.1 remains partial until that distributional result is checked.**

The mathematical model does not detect an unmodeled term inside the fitted design range. The source manuscript and supplement are unchanged.
