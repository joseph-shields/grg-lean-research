# PUB06 — exact two-orbit sensitivity

**Proposition 4.2 is partial.** Lean checks the source's squared-readout trace identity, the normal-Gram eigenvector equations, an explicit five-dimensional information matrix in a diagonal normal-Gram frame, its three separate eigenvectors, the two remaining characteristic roots, and the sharp maximum of the printed weakest-sensitivity expression. The full spectrum for arbitrary normals remains open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 4.2 — Exact two-orbit sensitivity|Source proposition]] · [[PUB06 - Proof Package|Paper proof map]].

## What is measured

For an STF tensor $Q$ and normals $n,m$, the exact squared signal is $\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2$. `twoFullReadingNormSquared` uses the same vector readout as Theorem 4.1. The source's normal Gram matrix is $B=nn^T+mm^T$, formalized as `twoFullNormalGram`. Lean proves

$$\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2=\operatorname{tr}(Q^2B)$$

in `two_full_reading_norm_trace`. This binds the proposition's opening calculation to the actual operator, with matrix symmetry used in the one-normal identity.

For unit $n,m$, `two_full_normal_gram_plus_eigenvector` and `two_full_normal_gram_minus_eigenvector` show that $n+m$ and $n-m$ have eigenvalues $1+n\cdot m$ and $1-n\cdot m$. `two_full_normal_gram_cross_kernel` shows $n\times m$ has eigenvalue zero. These are exact eigenvector equations; a full multiplicity and independence proof for $B$ remains to be recorded.

## Five-dimensional information in a diagonal frame

The supplement's normalized STF coordinates $v=(v_0,\ldots,v_4)$ specify

$$Q(v)=\begin{pmatrix}v_0/\sqrt2+v_1/\sqrt6&v_2/\sqrt2&v_3/\sqrt2\\v_2/\sqrt2&-v_0/\sqrt2+v_1/\sqrt6&v_4/\sqrt2\\v_3/\sqrt2&v_4/\sqrt2&-2v_1/\sqrt6\end{pmatrix}.$$

`two_full_frobenius_coordinates_norm` proves $\operatorname{tr}(Q(v)^2)=\sum_i v_i^2$. When $B=\operatorname{diag}(a,b,0)$, `two_full_diagonal_information_actual_readout` proves that the **actual** squared two-vector signal equals $v^T I_{a,b}v$, where

$$I_{a,b}=\begin{pmatrix}(a+b)/2&(a-b)/(2\sqrt3)&0&0&0\\(a-b)/(2\sqrt3)&(a+b)/6&0&0&0\\0&0&(a+b)/2&0&0\\0&0&0&a/2&0\\0&0&0&0&b/2\end{pmatrix}.$$

`two_full_diagonal_information_offdiag_eigenvectors` proves the last three coordinate axes are eigenvectors with eigenvalues $(a+b)/2$, $a/2$, and $b/2$. For $a=1+c$, $b=1-c$, `two_full_diagonal_block_characteristic` checks that $(2\pm\sqrt{1+3c^2})/3$ solve the characteristic equation of the leading $2\times2$ block. The Lean proof does not yet establish the corresponding nonzero eigenvectors, their multiplicities, or that every physical normal pair can be transported to this frame.

## Printed scalar bound

The source's proposed weakest STF information eigenvalue is $w(c)=(2-\sqrt{1+3c^2})/3$. `weakest_two_full_le_half_gap` proves $w(c)\le(1-c)/2$ for $c\ge0$, the comparison needed to place it below the smaller off-diagonal eigenvalue. `weakest_two_full_max_at_zero`, `weakest_two_full_at_zero`, and `weakest_two_full_eq_max_iff` prove $w(c)\le1/3$, with equality exactly at $c=0$. The formula has **not yet** been proved to be the least eigenvalue of the actual STF information operator, so these scalar facts do not certify the proposition.

## Remaining proof

Build the orthogonal physical-frame transport from arbitrary unit normals to $B=\operatorname{diag}(1+c,1-c,0)$, where $c=|n\cdot m|$. Complete the two diagonal-block eigenvectors and prove all five eigenvalues with multiplicities. Then bind the already checked scalar ordering to the least eigenvalue of the actual readout operator. Numerical conditioning and unequal real measurement errors are separate scopes.

Integrated Lean files: `Continuance/OrbitalQuadrupole/TwoFullSensitivity.lean`, `TwoFullInformationCoordinates.lean`, and `TwoFullSensitivityBounds.lean`. Fresh build and axiom evidence is in `verification/current-proof-receipt.json`; this page is a readable map, not a substitute for that receipt.
