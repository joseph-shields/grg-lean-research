# PUB05 Corollary 7.2 — physical projection

**Status: Lean checked.** The nearest positive unit-trace reconstruction exists, cannot enlarge Frobenius error to a physical target, and obeys the source's trace-distance bound capped at one.

## Source and state space

The frozen manuscript is sources/PUB05/source/paper.tex, Corollary 7.2, lines 282–291. The raw inverse is Hermitian and trace one; it can have a negative eigenvalue. The true state is positive and trace one.

The source-coordinate state map sends a fifteen-dimensional Euclidean vector to the exact Pauli reconstruction used by Theorem 7.1. Lean proves that its positive-state preimage is nonempty, closed and convex. Every positive unit-trace two-spin matrix is represented by its source coordinates, so minimizing over this set covers all admissible density matrices.

## Nearest-state and Frobenius guarantee

Mathlib's Hilbert projection theorem supplies a nearest physical point $p$ for every raw vector $x$. Its convex projection condition implies, for every physical target $z$,

$$
\|p-z\|_2\leq\|x-z\|_2.
$$

The exact Pauli trace-square identity gives

$$
\sqrt{\operatorname{tr}((\rho(u)-\rho(v))^2)}
  =\frac12\|u-v\|_2.
$$

Lean separately proves that the expression on the left equals Mathlib's matrix Frobenius norm for Hermitian differences: the trace of the square is the sum of squared absolute matrix entries. Therefore the projected matrix is Frobenius-nearest among **all** positive unit-trace two-spin matrices, and its Frobenius error to the true state cannot exceed that of the raw estimate. No positivity assumption is made for the raw estimate.

## Trace-distance bound and cap

Theorem 7.1 bounds the raw coordinate error. The four-dimensional Hermitian trace-norm inequality converts the projected Frobenius guarantee into the same printed trace-distance right-hand side.

For the cap, diagonalize the Hermitian difference $A=\rho_+-\rho$ with a unitary $U$. In that eigenbasis, the diagonal entries $b_i$ and $c_i$ of the transformed positive unit-trace states are nonnegative, and each family sums to one. Each real eigenvalue of $A$ equals $b_i-c_i$, so

$$
\frac12\|A\|_1
 =\frac12\sum_i|b_i-c_i|
 \leq\frac12\sum_i(b_i+c_i)=1.
$$

Combining both bounds gives the source's $\min(1,(\|e\|_2+\sqrt3\|D\|_2)/(2s_*))$ radius. The final Lean theorem also states that the source-coordinate representation of the true physical input is exactly the given matrix.

## Evidence and scope

The main declaration is source_physical_projection_corollary in Continuance/SpinReadout/PositivityProjection.lean. The supporting declarations include source_frobenius_distance_eq_matrix_norm, physical_trace_distance_le_one and physical_source_trace_distance_le_one. The result concerns deterministic Frobenius projection of the raw linear inverse; it does not assert maximum likelihood for the measurement noise or improvement of the raw estimate's actual trace distance. Independent specialist review and physical validation remain separate programme tasks.
