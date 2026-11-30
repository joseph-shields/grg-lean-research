# PUB06 — nuisance removal and rank

**Result:** [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 7.1 — Identifiability after nuisance removal|Proposition 7.1]].

**Status:** Partial. The exact identifiability criterion and a data-only linear inverse existence statement are Lean checked. The printed least-squares pseudoinverse, its covariance and the Gaussian residual law remain open.

## The checked rank criterion

Write the ideal data as $Dq+B\theta$, where $q\in\mathbb R^5$ and $\theta$ is unrestricted. An invertible whitening map $L$ preserves equality of records. Let $P$ be a linear map whose kernel is **exactly** the range of the whitened nuisance map $LB$. Then a difference in $q$ can be hidden by changing $\theta$ precisely when $PLD$ has a kernel. `nuisance_identifiable_iff_projected_injective` proves this in both directions; `nuisance_identifiable_iff_whitened` adds $L$. Since $q$ has five coordinates, `projected_injective_iff_rank_five` turns injectivity into rank five. `nuisance_identifiable_iff_rank_five` combines the steps.

For the source's orthogonal projector off $\operatorname{im}(LB)$, the kernel property follows from standard orthogonal-projection geometry. The present Lean theorem takes that property as an explicit hypothesis; constructing this particular projector in Lean is still open.

Under rank five, `exists_profiled_left_inverse_of_rank_five` constructs *some* linear left inverse of $PLD$. `profiled_estimate_noisy_eq` proves that applying it to measured data $Dq+B\theta+e$ returns $q$ plus the projected noise response, with no unknown nuisance term. This is a data-only reconstruction statement. The constructed left inverse is not yet identified with the source's $A^+=(A^TA)^{-1}A^T$ and therefore does not establish the printed covariance.

`nuisance_overlap_destroys_identifiability` supplies a sharp caution: if the nuisance design equals the tensor design, no tensor coefficient is identifiable, regardless of how well conditioned $D$ was before adding the nuisance.

## Remaining proof obligations

1. Construct the orthogonal projector off $\operatorname{im}(LB)$ and connect its kernel and self-adjoint idempotence to the source's $P$.
2. Build the full-rank least-squares pseudoinverse $A^+$ and show its estimator is the printed $A^+PLz$.
3. Starting from positive-definite $\Sigma$ and $L\Sigma L^T=I$, prove the propagated covariance $(A^TA)^{-1}$ for centered noise.
4. Under the separately stated correctly specified Gaussian law, prove the residual squared norm has the printed chi-square degrees of freedom $2N-\operatorname{rank}[LD\ LB]$.

The current proofs do not infer Gaussianity from a covariance matrix, or identify an unmodeled physical term that lies in the fitted design range. The manuscript and its supplement are unchanged.
