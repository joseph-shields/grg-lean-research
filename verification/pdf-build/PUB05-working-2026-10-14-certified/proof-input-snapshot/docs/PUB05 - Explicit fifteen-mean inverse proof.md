# PUB05 — explicit fifteen-mean inverse

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Theorem 5.1 — Explicit state inverse|Theorem 5.1]].
**Formal status:** Lean checked for the frozen source's fifteen scalar configurations, Bloch coefficient order, printed reconstruction formulas, exact determinant and inverse Frobenius square.

## What the fifteen numbers are

`sourceStateCoordinates` lists the real coefficients in the source order

$$v=(a_x,a_y,a_z,b_x,b_y,b_z,T_{xx},T_{xy},T_{xz},T_{yx},T_{yy},T_{yz},T_{zx},T_{zy},T_{zz})^T.$$

`sourceSchedule` lists exactly the fifteen means in `tab:schedule`: three first-spin axes after identity at phases $0$, $\pi$ and $\pi/2$; three axes after the positive $x$ quarter-turn at $\pi/2$; $x,y$ after the positive $y$ quarter-turn; and $z$ after the positive $z$ quarter-turn. Each entry is a separate scalar mean on repeated copies. The exact rational array `sourceMeasurementQ` transcribes the frozen `measurement_matrix_exact.csv`. Lean proves `source_schedule_matrix`: every one of these model-derived means equals the corresponding row of that matrix applied to $v$. This is the source-to-matrix binding, independent of the supplied inverse CSV.

`physicalSourceSchedule` evaluates the same fifteen configurations from the explicit first-spin unitary gates, swap evolution and Pauli matrix traces. `physical_source_schedule_eq` proves it equals `sourceSchedule` for every positive unit-trace two-spin state. Thus `physical_source_schedule_injective` states the theorem directly for physical density matrices and actual readouts.

## Exact inverse and displayed formulas

`sourceInverseQ` transcribes the frozen `inverse_matrix_exact.csv`. Lean's kernel checks `source_inverse_left`, the exact rational identity $K\mathcal M=I_{15}$; finite square-matrix algebra gives $\mathcal M K=I_{15}$ and $K=\mathcal M^{-1}$. Casting the identity to real matrices gives `source_schedule_reconstruction`, so multiplying the fifteen means by $K$ returns every coordinate of $v$. `sourceCoordinatesData` converts those coordinates back into $(a,b,T)$, and `source_schedule_injective` proves uniqueness.

`source_diagonal_inverse` verifies all three printed diagonal equations for $T_{xx},T_{yy},T_{zz}$. `source_offdiagonal_inverse` verifies the printed formulas for $S_{xz},S_{xy},S_{yz}$ with the source's oriented-correlation signs. These proofs expand the actual positive quarter-turn matrices and use exact real algebra; the inverse array alone is not taken as their proof. The already checked Bloch expansion turns recovered coefficients into the unique density matrix.

## Determinant and inverse norm

The determinant proof avoids an infeasible $15!$ permutation expansion. An exact rational elimination certificate supplies four row swaps and lower/upper triangular matrices $L,U$. Lean checks the matrix factorization against `sourceMeasurementQ`, both triangular properties, the even permutation sign and the diagonal products. `source_measurement_det` gives $\det\mathcal M=-1/128$ over $\mathbb Q$; `source_measurement_real_det` transfers the same value to the real measurement matrix.

Lean computes $\sum_{ij}(\mathcal M^{-1}_{ij})^2=131/2$ from exact rational entries and verifies the same identity for the actual real inverse in `source_real_inverse_frobenius_sq`. Both values use the source's fixed row and coefficient order.

## Supporting claim: why fifteen scalar means are necessary

The unnumbered paragraph after Theorem 5.1 makes a broader claim than the explicit inverse: **no linear readout with fewer than fifteen real scalar outputs can identify every physical state**. `ScalarLowerBound.lean` proves this separately in `fewer_than_fifteen_linear_means_noninjective`.

The proof first orders all fifteen Pauli basis operators exactly as the printed coordinate vector. Each is Hermitian and squares to the identity. A real coefficient of magnitude at most one gives a positive mixture of the two positive operators $I+P$ and $I-P$. Averaging all fifteen such mixtures shows that the Bloch density is positive whenever $|15v_j|\le1$ for every coordinate. The explicit positive scale

$$\varepsilon(v)=\frac{1}{15(1+\sum_j|v_j|)}$$

puts **every** real direction $v$ inside that physical neighborhood of the maximally mixed state. Pauli trace recovery proves that a nonzero $v$ gives a genuinely different density matrix. For any linear map $F:\mathbb R^{15}\to\mathbb R^m$ with $m<15$, rank-nullity supplies a nonzero $v$ in its kernel. The physical states with coordinates $0$ and $\varepsilon(v)v$ therefore have identical $m$ readouts. This proves the source's arbitrary-linear-readout lower bound without assuming a particular measurement schedule.

This supporting proof concerns scalar linear means on Bloch coordinates. It does not assert that every nonlinear or adaptive measurement protocol needs fifteen outputs. Theorem 5.1 supplies an attainable fifteen-mean linear schedule.

## Evidence and limits

The frozen manuscript, exact CSVs and their source checksums are bound in the package registry and verification receipt. `FiniteSchedule.lean` proves the numbered theorem; `ScalarLowerBound.lean` proves the separately registered supporting lower bound. No floating-point rounding, simulation or native-evaluation axiom is used for these exact clauses. Independent specialist review and full-page Obsidian visual QA remain open.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
