# PUB05 — eigenvalue projection onto physical states

**Status: Lean checked for exact projection and the declared quantitative certificate-admission contract.** Lean constructs the descending eigenvalue-label permutation, executes the four-entry prefix rule in its real-arithmetic model, and proves the reconstructed matrix is physical and Frobenius-nearest. The working edition distinguishes the original stored return from a certified physical candidate; unrestricted producer/backend success is not claimed.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Physical projection proof|Projection guarantees]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## Source and goal

The source statement is `sources/PUB05/source/paper.tex`, line 291. The implementation is `sources/PUB05/code/two_spin.py`, `project_density`, lines 134–142.

Given a Hermitian matrix $A$, write its spectral decomposition as

$$
A=U\operatorname{diag}(\lambda)U^*,\qquad U^*U=UU^*=I.
$$

The intended algorithm shifts and clips the real eigenvalues:

$$
p_i=\max(\lambda_i-t,0),\qquad\sum_i p_i=1,
$$

then returns $P=U\operatorname{diag}(p)U^*$. The proved mathematical theorem is that $P$ is positive, has trace one and minimizes the Frobenius distance to $A$ among all physical matrices.

## Nearest point of the probability simplex

For an arbitrary finite nonempty real vector $x$, let $p_i=\max(x_i-t,0)$ and suppose its sum is one. For every nonnegative vector $q$ with sum one, Lean proves

$$
\sum_i(x_i-p_i)(q_i-p_i)\leq0.
$$

If $p_i>0$, then $x_i-p_i=t$. If $p_i=0$, then $x_i\leq t$ and $q_i\geq0$. Each summand is therefore at most $t(q_i-p_i)$; their sum is zero because both vectors sum to one.

Expanding the squares gives the stronger distance bound

$$
\sum_i(p_i-x_i)^2+\sum_i(q_i-p_i)^2\leq\sum_i(q_i-x_i)^2.
$$

Thus the clipped vector is nearest in squared Euclidean distance. The proof applies to every real input, including repeated eigenvalues and zero clipped entries.

## A normalizing threshold exists

The threshold premise is discharged by a separate theorem for every finite nonempty input. Define $L=1+\sum_i|x_i|$. The continuous function

$$
F(t)=\sum_i\max(x_i-t,0)
$$

satisfies $F(L)=0$ and $F(-L)\geq1$. The intermediate value theorem supplies a threshold with $F(t)=1$. No input normalization or optimizer-existence assumption is required.

## Lifting the result to matrices

Take any positive trace-one competitor $\rho$ and set $Q=U^*\rho U$. Its diagonal entries are nonnegative real numbers with sum one. Unitary conjugation preserves the Frobenius norm, so

$$
\|\rho-A\|_F^2=\|Q-\operatorname{diag}(\lambda)\|_F^2.
$$

The right side includes all off-diagonal squared entry norms. Dropping those nonnegative terms yields

$$
\sum_i(Q_{ii}-\lambda_i)^2\leq\|\rho-A\|_F^2.
$$

The simplex theorem compares $p$ with the diagonal of $Q$. Consequently,

$$
\|P-A\|_F^2=\sum_i(p_i-\lambda_i)^2\leq\|\rho-A\|_F^2.
$$

Lean proves this with Mathlib's actual Hermitian spectral decomposition and matrix Frobenius norm. Positivity and trace one of $P$ follow from the nonnegative normalized diagonal and unitary reconstruction. The competitor may have arbitrary off-diagonal entries.

## The source four-entry threshold rule

For a descending vector $x_0\geq x_1\geq x_2\geq x_3$, define the four prefix thresholds

$$
t_k=\frac{\sum_{j=0}^{k}x_j-1}{k+1}\qquad(k=0,1,2,3).
$$

The source selects the last index $k$ satisfying $x_k>t_k$ and uses $t=t_k$. The first test always succeeds because $x_0>x_0-1$. Lean proves the selected index is the last positive test and that clipping at its threshold sums to one for every descending real input.

The proof covers all four possible active-prefix lengths. A failed next-prefix test forces the following eigenvalue below the selected threshold. Descending order then bounds every remaining entry. Equality at the threshold gives a zero clipped entry and is included.

An explicit equivalence from the four ordered labels to the source eigenvalue labels transfers normalization back to the original eigenvalue order. `source_ordered_spectral_projection_theorem` combines this with the physical nearest-matrix result.

## The sorting step is proved

The sorting construction starts with all four distinct eigenvalue labels. It uses the library's merge sort, comparing the associated real eigenvalues in descending order.

Lean proves the resulting list has length four, contains every label, has no duplicates and is ordered by the corresponding eigenvalues. Its indexed entries therefore form a bijection. Tied eigenvalues retain their distinct labels; no distinct-eigenvalue hypothesis is required.

This produces the label equivalence and descending-order inequalities needed above. `source_computed_spectral_projection_theorem` establishes the physical nearest-matrix guarantee for every Hermitian input without a supplied sorting assumption.

## Connecting the source operations

The following table records the exact-arithmetic correspondence to the pinned source routine. The numerical behavior of these operations remains a separate gate.

| Source operation | Lean mathematical operation and result |
|---|---|
| `np.linalg.eigh(h)` | Actual Hermitian spectral decomposition and unitary eigenvector matrix |
| `np.sort(eig)[::-1]` | Proved descending label permutation; original eigenvalue labels remain available |
| `np.cumsum(descending)-1` | `sourceCumulativeEigenvalueShift`, the prefix sum minus one |
| Last positive index from `np.nonzero` | Maximum of the proved nonempty positive-prefix test set; equals the checked active index |
| `c[k]/(k+1)` | `sourceExactArithmeticThreshold`; proved equal to the normalizing prefix threshold |
| `np.maximum(eig-threshold,0)` | Original-order `sourceSimplexClip`, with nonnegative entries summing to one |
| `(u*p)@u.conj().T` | Column scaling equals multiplication by the clipped diagonal, followed by unitary reconstruction |

The first prefix test always succeeds, so selecting the last positive test is defined in the exact model. Lean proves that this direct source-operation model equals the computed spectral estimator. `source_exact_arithmetic_projection_theorem` then gives positivity, trace one and the universal nearest-matrix guarantee.

## Remaining source correspondence

The mathematical algorithm uses exact Hermitian inputs, exact real arithmetic and an exact unitary eigendecomposition. The Python routine uses floating-point arithmetic, a numerical eigensolver and a finite Hermitian input tolerance. These need an explicit numerical error contract and their own verification. Source hashing records code identity and does not prove unrestricted Python/NumPy correctness.

[[PUB05 - Numerical projection certificates proof|The numerical certificate proof]] now establishes a general posterior excess-loss/distance contract and physical normalization without an exact unitary premise. It also binds one actual source return to a Lean-checked trace defect and error below $10^{-15}$. The runtime and input-tolerance checkers have universal soundness proofs and twelve source-bound kernel-certified records.

## Formal evidence

- `Continuance/SpinReadout/SimplexProjection.lean`: clipping, variational and distance bounds, threshold existence.
- `Continuance/SpinReadout/SpectralProjection.lean`: matrix norm identities, positivity, trace one and `source_spectral_projection_exists` for every Hermitian input.
- `Continuance/SpinReadout/SortedSimplex.lean`: source prefix rule, normalization, permutation transfer and `source_ordered_spectral_projection_theorem` under the explicit descending-order contract.
- `Continuance/SpinReadout/EigenvalueSorting.lean`: actual label sorting, bijection and descending-order proofs, and unconditional `source_computed_spectral_projection_theorem`.
- `Continuance/SpinReadout/ProjectionSourceArithmetic.lean`: cumulative shifts, nonempty positive tests, last index, threshold and column-scaling correspondence; `source_exact_arithmetic_projection_theorem` assembles the source-operation mathematical model.

`claim-registry.json` records checked and pending subclaims under `PUB05/SPECTRAL-PROJECTION-ALGORITHM`. All public declarations are included in the standard axiom audit.
