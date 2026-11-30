# PUB05 — exchange energies of the swap sectors

**Source:** working paper line 55. **Formal status:** Lean checked as `PUB05/SWAP-SECTOR-ENERGIES`.

The source Hamiltonian is

$$
H=\frac A2\mathsf S-\frac A4 I.
$$

The symmetric two-spin sector has swap eigenvalue $+1$, so every vector in it has energy $A/4$. The antisymmetric sector has swap eigenvalue $-1$, so every vector in it has energy $-3A/4$. In the spin-$1/2$ terminology used by the paper, these are the triplet and singlet sectors.

`Continuance/SpinReadout/EnergySectors.lean` proves both scalar identities for **every** vector satisfying the relevant swap eigenrelation. It uses the [[PUB05 - Free first-spin readout class proof|checked Pauli-to-swap Hamiltonian identity]] and exact matrix-vector algebra. The paper assumes $A>0$; the algebraic identities themselves hold for every real $A$.

This result fixes model eigenvalues once $A$ is supplied. It does not measure or derive the effective hydrogen coupling, construct a selective pulse apparatus, or claim laboratory validation.

[[PUB05 - Unnumbered assertions inventory|Source-line inventory]] · [[PUB05 - Proof Package|PUB05 package]]
