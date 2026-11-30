# PUB04 — single-defect stationary profile

**Source:** current working PUB04 paper, lines 269–277. **Status:** Lean checked as `PUB04/SINGLE-DEFECT-EIGENSTATE`.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Spectral preservation under finite pinning proof|Finite profile theorem]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

## Exact statement

Let $L$ be the paper's 240-root graph Laplacian, $a>0$, and $G_a=(L+aI)^{-1}$. For a chosen label $i$, set $\psi=G_ae_i$ and $\Delta_a=1/(G_a)_{ii}$. Lean proves

$$
\bigl(L-\Delta_a e_ie_i^\mathsf{T}\bigr)\psi=-a\psi.
$$

Thus the resolvent column is an eigenvector of the specified single-defect operator with eigenvalue $-a$. This is the mathematical stationary-profile construction used before Proposition 6.1. It does not assert that a laboratory source with the required defect can be maintained.

## Why it holds

The checked spectral resolvent identity gives $(L+aI)G_a=I$. Applied to $e_i$, it says $(L+aI)\psi=e_i$. The rank-one matrix $e_ie_i^\mathsf{T}$ sends $\psi$ to its $i$th coordinate times $e_i$, which is $(G_a)_{ii}e_i$. The actual root resolvent has strictly positive entries, so $\Delta_a$ exists and its defect term is exactly $e_i$. Subtracting leaves $L\psi-e_i=-a\psi$.

`Continuance/SourcePairFiltering/DefectEigenstate.lean` checks both the general rank-one identity and its actual 240-root instance. The eigenstate is a vector; the source's probability profile is the squared, normalized wavefunction, as handled by the separate [[PUB04 - Spectral preservation under finite pinning proof|finite-pinning theorem]].
