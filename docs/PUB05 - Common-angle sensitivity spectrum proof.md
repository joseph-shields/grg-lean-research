# PUB05 — common-angle sensitivity spectrum

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 6.1 — Exact common-angle spectrum|Proposition 6.1]].
**Formal status:** Lean checked for the source's three orthogonal equal-angle rotations, Frobenius input norm and unweighted Euclidean norm of nine contrast components.

## The map and its geometry

The input is a symmetric correlation remainder

$$S=\begin{pmatrix}x&y&u\\y&z&v\\u&v&w\end{pmatrix}.$$

The source map is $L(S)=(\operatorname{cvec}(R_xS),\operatorname{cvec}(R_yS),\operatorname{cvec}(R_zS))$, where each rotation has the same angle $\theta$. `commonAngleContrasts` uses the actual Rodrigues matrices and oriented-correlation operation already established for PUB05. `common_angle_norm_formula` proves directly from those rotations that

$$\|L(S)\|_2^2=(1-\cos\theta)(y^2+u^2+v^2)+\frac{\sin^2\theta}{4}\bigl((x+z+w)^2+x^2+z^2+w^2\bigr).$$

`symmetric_frobenius_inner_eq_matrix_sum` proves that the coordinate pairing used below is the actual matrix Frobenius pairing. Its off-diagonal terms have weight two because each appears in two matrix positions. `common_angle_gram_is_contrast_gram` proves the full bilinear identity $\langle p,Gq\rangle_F=\langle Lp,Lq\rangle_2$ by polarization. Thus the six-by-six matrix `commonAngleGram` is exactly $L^*L$ in the source's stated geometry, not merely a matrix with the same diagonal quadratic values.

## Three invariant subspaces and multiplicities

Write $d=\sin^2\theta/4$ and $h=(1-\cos\theta)/2$. In coordinate order $(x,y,z,u,v,w)$, Lean checks

$$G=\begin{pmatrix}
2d&0&d&0&0&d\\
0&h&0&0&0&0\\
d&0&2d&0&0&d\\
0&0&0&h&0&0\\
0&0&0&0&h&0\\
d&0&d&0&0&2d
\end{pmatrix}.$$

The fixed eigenframe has columns $(1,0,-1,0,0,0)$ and $(1,0,1,0,0,-2)$ for the diagonal trace-free subspace; the three coordinate vectors for $y,u,v$ for the symmetric off-diagonal subspace; and $(1,0,1,0,0,1)$ for scalar matrices. Lean verifies the listed columns, their pairwise Frobenius orthogonality, an exact rational inverse for the frame, and $GQ=Q\operatorname{diag}(d,d,h,h,h,4d)$. The inverse proves that these six directions span the entire symmetric sector.

`common_angle_gram_charpoly` therefore proves the characteristic polynomial

$$\bigl(t-\tfrac{\sin^2\theta}{4}\bigr)^2
  \bigl(t-\tfrac{1-\cos\theta}{2}\bigr)^3
  \bigl(t-\sin^2\theta\bigr),$$

including the stated multiplicities even at angles where values coincide. The three named subspaces remain invariant at those endpoints because the same fixed eigenframe diagonalizes $G$ for every real $\theta$.

## Evidence and scope

The trusted proof is `Continuance/SpinReadout/AngleSpectrum.lean`, bound to frozen PUB05 Proposition 6.1 in `claim-registry.json` and the current verification receipt. The spectrum concerns unweighted contrast noise after the free components have been removed. It does not claim a complete covariance spectrum for raw fifteen means or optimality across unequal shot allocations. Independent specialist review and full-page Obsidian visual QA remain open.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
