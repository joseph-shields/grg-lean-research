# PUB06 — exact two-orbit sensitivity

**Proposition 4.2 is partial.** Lean now constructs a diagonalizing frame for every pair of unit normals, including parallel pairs, and proves that the canonical five-dimensional quadratic form equals the actual squared two-vector readout through a linear equivalence onto all STF tensors. The canonical five eigenvectors, least candidate value and perpendicular scalar optimum are checked. A named physical information-operator spectrum theorem remains open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 4.2 — Exact two-orbit sensitivity|Source proposition]] · [[PUB06 - Proof Package|Paper proof map]].

## What is measured

For an STF tensor $Q$ and normals $n,m$, the exact squared signal is $\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2$. `twoFullReadingNormSquared` uses the same vector readout as Theorem 4.1. The source's normal Gram matrix is $B=nn^T+mm^T$, formalized as `twoFullNormalGram`. Lean proves

$$\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2=\operatorname{tr}(Q^2B)$$

in `two_full_reading_norm_trace`. This binds the proposition's opening calculation to the actual operator, with matrix symmetry used in the one-normal identity.

For unit $n,m$, `two_full_normal_gram_plus_eigenvector` and `two_full_normal_gram_minus_eigenvector` show that $n+m$ and $n-m$ have eigenvalues $1+n\cdot m$ and $1-n\cdot m$. `two_full_normal_gram_cross_kernel` shows $n\times m$ has eigenvalue zero. The normalized versions become an orthonormal eigenframe when the normals are not parallel. A separate auxiliary-frame proof handles parallel normals.

## Five-dimensional information in a diagonal frame

The supplement's normalized STF coordinates $v=(v_0,\ldots,v_4)$ specify

$$Q(v)=\begin{pmatrix}v_0/\sqrt2+v_1/\sqrt6&v_2/\sqrt2&v_3/\sqrt2\\v_2/\sqrt2&-v_0/\sqrt2+v_1/\sqrt6&v_4/\sqrt2\\v_3/\sqrt2&v_4/\sqrt2&-2v_1/\sqrt6\end{pmatrix}.$$

`two_full_frobenius_coordinates_norm` proves $\operatorname{tr}(Q(v)^2)=\sum_i v_i^2$. `two_full_frobenius_coordinates_left_inverse` and `two_full_frobenius_coordinates_right_inverse` give an explicit inverse to these coordinates; `two_full_frobenius_stf_surjective` proves every STF tensor has such a representation. When $B=\operatorname{diag}(a,b,0)$, `two_full_diagonal_information_actual_readout` proves that the **actual** squared two-vector signal equals $v^T I_{a,b}v$, where

$$I_{a,b}=\begin{pmatrix}(a+b)/2&(a-b)/(2\sqrt3)&0&0&0\\(a-b)/(2\sqrt3)&(a+b)/6&0&0&0\\0&0&(a+b)/2&0&0\\0&0&0&a/2&0\\0&0&0&0&b/2\end{pmatrix}.$$

`two_full_diagonal_information_offdiag_eigenvectors` proves the last three coordinate axes are eigenvectors with eigenvalues $(a+b)/2$, $a/2$, and $b/2$. For $a=1+c$, $b=1-c$, put $r=\sqrt{1+3c^2}$ and $t=c/\sqrt3$. The other two eigenvectors are $((1+r)/3,t,0,0,0)$ and $(t,(-1-r)/3,0,0,0)$, with eigenvalues $(2+r)/3$ and $(2-r)/3$. `two_full_upper_eigenvector_equation` and `two_full_lower_eigenvector_equation` verify their exact matrix equations. The vectors stay nonzero at $c=0$; their two-coordinate determinant is strictly negative. `two_full_canonical_eigenvectors_independent` and `two_full_canonical_eigenvectors_span` prove that these two plus the three coordinate axes form a basis of all five STF coordinates. This accounts for algebraic multiplicity even where numerical eigenvalues coincide. `two_full_canonical_lowest_candidate` proves the lower root is no larger than the other four for $c\ge0$.

## Rotating the physical frame

For any orthogonal $E$, `two_full_reading_norm_orthogonal_invariant` proves that simultaneously sending $(Q,n,m)$ to $(EQE^T,En,Em)$ preserves the **actual** squared two-vector signal. `two_full_frobenius_norm_orthogonal_invariant` proves $\operatorname{tr}[(EQE^T)^2]=\operatorname{tr}(Q^2)$, so this change also preserves the tensor norm used in the proposition. `two_full_normal_gram_rotates` proves $B(En,Em)=E B(n,m) E^T$.

`two_full_diagonal_frame_exists` now supplies an orthogonal $E$ for **every** unit-normal pair with $E^TBE=\operatorname{diag}(1+c,1-c,0)$ and $c=|n\cdot m|$. For $c<1$, its columns are the normalized sum, difference and cross-product axes after orienting the second normal to make its dot product nonnegative. The orientation flip leaves $B$ unchanged. For $c=1$, `two_full_parallel_diagonal_frame_exists` uses an auxiliary unit normal to complete the common axis and obtains $\operatorname{diag}(2,0,0)$. `two_full_actual_information_representation` then proves $v^T I_{1+c,1-c}v$ equals the actual squared readout of the rotated tensor. `twoFullPhysicalCoordinateLinearEquiv` proves those rotated coordinates are a linear bijection onto every physical STF tensor.

## Printed scalar bound

The source's proposed weakest STF information eigenvalue is $w(c)=(2-\sqrt{1+3c^2})/3$. `weakest_two_full_le_half_gap` proves $w(c)\le(1-c)/2$ for $c\ge0$, the comparison needed to place it below the smaller off-diagonal eigenvalue. `weakest_two_full_max_at_zero`, `weakest_two_full_at_zero`, and `weakest_two_full_eq_max_iff` prove $w(c)\le1/3$, with equality exactly at $c=0$. The formula has **not yet** been proved to be the least eigenvalue of the actual STF information operator, so these scalar facts do not certify the proposition.

## Remaining proof

Define the physical STF information operator, or its Gram matrix, from the linear full-vector readout. Prove that the checked isometric coordinate representation carries this named operator to $I_{1+c,1-c}$, then transfer the five eigenpairs and least eigenvalue to it. Numerical conditioning and unequal real measurement errors are separate scopes.

Integrated Lean files: `Continuance/OrbitalQuadrupole/TwoFullSensitivity.lean`, `TwoFullInformationCoordinates.lean`, `TwoFullFrobeniusEquiv.lean`, `TwoFullInformationEigenbasis.lean`, `TwoFullInformationFrame.lean`, `TwoFullDiagonalFrame.lean`, `TwoFullPhysicalCoordinates.lean`, and `TwoFullSensitivityBounds.lean`. Fresh build and axiom evidence is in `verification/current-proof-receipt.json`; this page is a readable map, not a substitute for that receipt.
