# PUB04 — class allocation and covariance

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 7.1 — Allocation for one sector and for all sectors|Theorem 7.1]].
**Formal status:** Lean checked for the exact printed five-class response table and an explicit independent class-mean model. `Continuance/SourcePairFiltering/Allocation.lean` proves the allocation and table identities; `Continuance/SourcePairFiltering/AllocationVariance.lean` proves the probability statements.

## The class-mean estimator

The manuscript's inverse row is $a_l(s)=w_sc_l(s)/d_l$. `root_unbiased_linear_estimator_unique` proves that any linear combination $\sum_s b_sY_s$ equal to $F_l$ for **every** spectral coefficient vector has $b_s=a_l(s)$ at all five classes. `root_stratified_estimator_unbiased` additionally proves that the resulting random estimator has expectation $F_l$ when each class mean has its declared spectral expectation.

For pairwise independent square-integrable class means with variances $\sigma_s^2/m_s$, `root_stratified_estimator_variance` proves their linear-combination variance is exactly $\sum_s a_l(s)^2\sigma_s^2/m_s$. `independent_sample_mean_variance` separately proves the premise $\sigma^2/n$ from $n>0$ pairwise independent equal-variance integer trials. The source then optimizes the stated continuous relaxation in which allocations $m_s$ may be real.

## Continuous allocation

Write $b_s=|a_l(s)|\sigma_s$. For positive continuous allocations $m_s$, `continuous_allocation_lower_bound` applies the finite Cauchy–Schwarz inequality:

$$\frac{(\sum_s b_s)^2}{\sum_s m_s}\leq\sum_s\frac{b_s^2}{m_s}.$$

`optimalAllocation` sets $m_s=M b_s/\sum_t b_t$. `optimal_allocation_fraction` verifies the displayed fraction. `continuous_allocation_active_support_optimal` proves this allocation spends exactly $M$ and attains $(\sum_s b_s)^2/M$ for **nonnegative** $b_s$ with positive total weight, even when some $b_s=0$. Only classes with $b_s>0$ need positive trial counts; any competing allocation may spend extra trials on zero-weight classes. `root_noise_weight_positive` and `root_stratified_continuous_optimum` bind this result to the exact five-class inverse row and positive noise scales. Zero coefficients receive zero candidate trials.

For common $\sigma$, `root_equal_noise_optimum_via_max_contrast` proves the source identity $\operatorname{Var}_{\min}=4\sigma^2/[M(D_l^{\max})^2]$ for each nonconstant sector and positive budget.

## Population allocation

`root_population_covariance_pairing` verifies the exact five-class identity

$$\sum_s\frac{a_l(s)a_k(s)}{w_s}=\frac{\delta_{lk}}{d_l}.$$

`root_population_allocation_covariance` combines the finite identity with independent equal-variance class means at $m_s=Mw_s$ to prove the manuscript's diagonal covariance $\sigma^2\delta_{lk}/(Md_l)$ as a random-variable statement.

The continuous optimum does not prescribe integer trial counts. Rounding changes the objective and needs a fresh calculation. The concrete 240-root graph binding of the printed response table remains open under Proposition 4.1; this proof is for the table the manuscript states.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
