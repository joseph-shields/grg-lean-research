# PUB06 — exact two-orbit sensitivity

**Proposition 4.2 is Lean checked within the paper's exact equal-noise full-vector model.** The proof covers every pair of unit normals, including parallel pairs, and identifies the unique physical STF information operator through the actual two-vector readout. Its five eigenvalues, multiplicities, least value and perpendicular optimum are formalized.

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

`two_full_diagonal_frame_exists` supplies an orthogonal $E$ for **every** unit-normal pair with $E^TBE=\operatorname{diag}(1+c,1-c,0)$ and $c=|n\cdot m|$. For $c<1$, its columns are the normalized sum, difference and cross-product axes after orienting the second normal to make its dot product nonnegative. The orientation flip leaves $B$ unchanged. For $c=1$, `two_full_parallel_diagonal_frame_exists` uses an auxiliary unit normal to complete the common axis and obtains $\operatorname{diag}(2,0,0)$. `two_full_actual_information_representation` proves $v^T I_{1+c,1-c}v$ equals the actual squared readout of the rotated tensor. `twoFullPhysicalCoordinateLinearEquiv` proves those rotated coordinates are a linear bijection onto every physical STF tensor.

## The physical information operator

Write $F$ for the rotated normalized-coordinate map. `two_full_physical_coordinate_frobenius_pair` proves $\operatorname{tr}[F(v)F(w)]=v\cdot w$ for **all** coordinate vectors, not just when $v=w$. The actual data pairing is

$$D_{n,m}(Q,R)=(Qn)\cdot(Rn)+(Qm)\cdot(Rm).$$

`two_full_physical_information_readout_pair` derives $D_{n,m}(F(v),F(w))=v^TI_{1+c,1-c}w$ by polarization of the checked quadratic identity. `twoFullPhysicalInformationOperator` transports $I_{1+c,1-c}$ to the physical STF space. `two_full_physical_information_is_readout_operator` then proves its defining identity $\operatorname{tr}[Q\,\mathcal I(R)]=D_{n,m}(Q,R)$ for **every** $Q,R\in\mathrm{STF}$. `two_full_physical_information_unique` and `two_full_physical_information_frame_independent` show that this operator is uniquely determined by the measured vectors and does not depend on the chosen diagonalizing frame.

`two_full_actual_information_spectrum` transfers all five matrix eigenvector equations to that physical operator for every unit-normal pair. `two_full_physical_eigenvectors_span` and `two_full_physical_eigenvectors_independent` prove that the transported vectors form a basis of the five-dimensional STF space, counting repeated numerical eigenvalues with their eigendirections. `two_full_physical_information_eigenvalue_list` proves that every nonzero eigenvector has one of the five listed values. `two_full_physical_information_lower_is_least` proves the lower root is attained and no eigenvalue is smaller.

## Printed scalar bound

The least STF information eigenvalue is $w(c)=(2-\sqrt{1+3c^2})/3$. `weakest_two_full_le_half_gap` proves $w(c)\le(1-c)/2$ for $c\ge0$, the comparison needed to place it below the smaller off-diagonal eigenvalue. `two_full_actual_least_sensitivity_optimum` proves the actual least eigenvalue is at most $1/3$, with equality exactly when $n\cdot m=0$. Thus perpendicular unit normals attain the source optimum under the stated equal-noise full-vector convention.

## Scope and remaining review

The formal result is an exact linear-algebra theorem. It uses unit normals and Euclidean weighting of the six full-vector data components, matching the manuscript's equal independent variance convention. It makes no claim about unequal observed apsidal and nodal errors, finite-precision recovery, or physical calibration. Independent specialist and measurement review remain open.

Integrated Lean files: `Continuance/OrbitalQuadrupole/TwoFullSensitivity.lean`, `TwoFullInformationCoordinates.lean`, `TwoFullFrobeniusEquiv.lean`, `TwoFullInformationEigenbasis.lean`, `TwoFullInformationFrame.lean`, `TwoFullDiagonalFrame.lean`, `TwoFullPhysicalCoordinates.lean`, `TwoFullPhysicalInformation.lean`, and `TwoFullSensitivityBounds.lean`. Fresh build and axiom evidence is in `verification/current-proof-receipt.json`; this page is a readable map, not a substitute for that receipt.
