# PUB06 — exact two-orbit sensitivity

**Proposition 4.2 is partial.** Lean checks the source's squared-readout trace identity, the three normal-Gram eigenvector equations, and the sharp maximum of the printed weakest-sensitivity expression. The actual five-dimensional STF information-operator spectrum remains open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 4.2 — Exact two-orbit sensitivity|Source proposition]] · [[PUB06 - Proof Package|Paper proof map]].

## What is measured

For an STF tensor $Q$ and normals $n,m$, the exact squared signal is $\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2$. `twoFullReadingNormSquared` uses the same vector readout as Theorem 4.1. The source's normal Gram matrix is $B=nn^T+mm^T$, formalized as `twoFullNormalGram`. Lean proves

$$\lVert Qn\rVert_2^2+\lVert Qm\rVert_2^2=\operatorname{tr}(Q^2B)$$

in `two_full_reading_norm_trace`. This binds the proposition's opening calculation to the actual operator, with matrix symmetry used in the one-normal identity.

For unit $n,m$, `two_full_normal_gram_plus_eigenvector` and `two_full_normal_gram_minus_eigenvector` show that $n+m$ and $n-m$ have eigenvalues $1+n\cdot m$ and $1-n\cdot m$. `two_full_normal_gram_cross_kernel` shows $n\times m$ has eigenvalue zero. These are exact eigenvector equations; a full multiplicity and independence proof for $B$ remains to be recorded.

## Printed scalar bound

The source's proposed weakest STF information eigenvalue is $w(c)=(2-\sqrt{1+3c^2})/3$. `weakest_two_full_le_half_gap` proves $w(c)\le(1-c)/2$ for $c\ge0$, the comparison needed to place it below the smaller off-diagonal eigenvalue. `weakest_two_full_max_at_zero`, `weakest_two_full_at_zero`, and `weakest_two_full_eq_max_iff` prove $w(c)\le1/3$, with equality exactly at $c=0$. The formula has **not yet** been proved to be the least eigenvalue of the actual STF information operator, so these scalar facts do not certify the proposition.

## Remaining proof

Use the supplement's Frobenius-orthonormal five-tensor basis to express the actual map $Q\mapsto(Qn,Qm)$ as a six-by-five matrix. Prove its Gram matrix is the source's information operator under the stated Frobenius and Euclidean norms. Rotate to the eigendirections of $B$, verify the three off-diagonal and two diagonal eigenvalues with their multiplicities, then bind the already checked scalar ordering and $c=|n\cdot m|$ to the least actual eigenvalue. Numerical conditioning and unequal real measurement errors are separate scopes.

Integrated Lean files: `Continuance/OrbitalQuadrupole/TwoFullSensitivity.lean` and `TwoFullSensitivityBounds.lean`. Fresh build and axiom evidence is in `verification/current-proof-receipt.json`; this page is a readable map, not a substitute for that receipt.
