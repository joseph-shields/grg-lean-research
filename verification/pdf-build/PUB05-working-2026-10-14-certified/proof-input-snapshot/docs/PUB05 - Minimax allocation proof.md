# PUB05 Proposition 7.3 — continuous minimax allocation

**Status: Lean checked within the stated independent binary-shot model and continuous design relaxation.** Lean derives the actual finite-shot law, sample-mean and inverse covariance, expected squared matrix Frobenius loss, exact physical worst case and positive-real allocation optimum.

## Source and assumptions

The frozen source is `sources/PUB05/source/paper.tex`, Proposition 7.3 and the adjacent covariance equation, lines 294–326. The supplement assumes independent trials within each configuration, independent batches across configurations, identical initial density matrices and ideal fixed controls.

The inverse $K$ is the exact fifteen-by-fifteen matrix from [[PUB05 - Explicit fifteen-mean inverse proof|Theorem 5.1]], with the printed coordinate order. Actual experiments use positive integer shot counts $n_i$. The positive real allocations $N_i$ in Proposition 7.3 form a continuous design relaxation of the same risk formula. An exact integer allocation optimum is not claimed.

## Physical means and the finite probability law

The checked physical schedule evaluates unitary preparations and swap evolution followed by Pauli measurements. Each observable is Hermitian and squares to the identity. Its mean on every positive trace-one input therefore lies in $[-1,1]$.

Lean proves this bound through the existing physical history identities. For a Hermitian involution $P$, positivity makes the trace of $(I\pm P)\rho(I\pm P)$ nonnegative. Cyclicity of trace and $P^2=I$ give $2(1\pm\operatorname{tr}(\rho P))\geq0$. These two inequalities give the required mean bound. The checked unitary preparation and swap identities preserve these properties.

A binary shot with mean $y$ has probabilities

$$
p_y(+1)=\frac{1+y}{2},\qquad p_y(-1)=\frac{1-y}{2}.
$$

Lean checks nonnegativity for $|y|\leq1$, total mass one, first moment $y$ and second moment one. The shot index records both the configuration and its shot number. On the finite space of all shot strings, the joint probability is the product of individual probabilities. Lean proves this product law nonnegative and normalized for every physical input. Independence is explicit in this product law.

## Sample means and inverse covariance

Let $\widehat y_i$ be the average of the $n_i$ shots in configuration $i$. The product law gives

$$
\mathbb E X_s=y_s,\qquad
\mathbb E X_s^2=1,\qquad
\mathbb E X_sX_t=y_sy_t\quad(s\ne t).
$$

Lean expands the finite sample sums and derives

$$
\mathbb E\widehat y_i=y_i,\qquad
\mathbb E[(\widehat y_i-y_i)(\widehat y_j-y_j)]
=\begin{cases}(1-y_i^2)/n_i,&i=j,\\0,&i\ne j.\end{cases}
$$

Applying the actual source inverse $\widehat v=K\widehat y$ gives an unbiased estimate of the true coordinates and

$$
\operatorname{Cov}(\widehat v)
=K\operatorname{diag}\!\left(\frac{1-y_i^2}{n_i}\right)K^T.
$$

This covariance is derived from the finite probability law. The source's covariance equation is not assumed as an extra hypothesis.

## Expected matrix loss and the physical worst case

The Pauli basis identifies the actual matrix Frobenius norm through

$$
\|\widehat\rho-\rho\|_F^2
=\frac14\sum_j(\widehat v_j-v_j)^2.
$$

Finite expectation commutes with the sum, so the expected loss is one quarter of the covariance trace. Lean sums the squared entries of the exact rational inverse columns and obtains

$$
w=(11/4,11/4,19/4,11/4,11/4,19/4,4,6,6,3,6,6,8,3,3).
$$

Consequently,

$$
\mathbb E\|\widehat\rho-\rho\|_F^2
=\frac14\sum_i\frac{w_i(1-y_i^2)}{n_i}
\leq\frac14\sum_i\frac{w_i}{n_i}.
$$

The physical maximally mixed state has zero Bloch coordinates and makes every source mean zero. It attains the upper bound. Lean therefore proves the supremum over all physical source-coordinate states equals the displayed value for every positive integer count vector.

## Continuous optimum

The continuous relaxation uses $N_i>0$ with $\sum_iN_i=B>0$. Set $S=\sum_i\sqrt{w_i}$. The exact weights are positive, so $S>0$.

Mathlib's finite Cauchy–Schwarz inequality gives

$$
\frac{S^2}{B}\leq\sum_i\frac{w_i}{N_i}.
$$

Lean proves that

$$
N_i^*=\frac{B\sqrt{w_i}}{S}
$$

is positive, sums to $B$, and attains equality. Thus the minimum relaxed worst-case risk is $S^2/(4B)$. The assembled theorem includes both the actual integer-shot risk and this continuous optimum. Integer rounding would require a separate optimization result.

## Scope and Lean evidence

The result concerns the raw linear estimate. Positivity projection changes its distribution and can introduce bias; the covariance here is the covariance before projection. Correlated shots, drift, detector imperfections and uncertain effective operators require an altered sampling model. No empirical confidence or coverage result is claimed by this proposition.

The source's numerical $B=30{,}000$ comparison is supplementary computation. The adjacent unnumbered confidence inequality has a different proof obligation.

The Lean sources are `Continuance/SpinReadout/Allocation.lean`, `FiniteShots.lean` and `AllocationShots.lean`. The main assembled declaration is `source_allocation_minimax_shots_and_relaxation`. Key bridges are `source_physical_shot_law`, `source_shot_physical_covariance`, `source_shot_expected_matrix_frobenius_square` and `source_physical_shot_risk_sup`.
