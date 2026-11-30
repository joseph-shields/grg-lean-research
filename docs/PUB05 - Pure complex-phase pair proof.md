# PUB05 — pure complex-phase pair

**Source:** current working paper 0.1c, line 104. **Status:** Lean checked as `PUB05/PURE-COMPLEX-PHASE-PAIR` under the paper's fixed exchange Hamiltonian and ideal readout model.

[[PUB05 - Proof Package|Numbered results]] · [[PUB05 - Supporting claims and evidence|Supporting claims]] · [[PUB05 - Unnumbered assertions inventory|Source-line map]]

## The two states

In the computational basis the paper chooses

$$
\lvert\psi_\pm\rangle=
\frac{\lvert01\rangle\pm i\lvert10\rangle}{\sqrt2},
\qquad \rho_\pm=\lvert\psi_\pm\rangle\langle\psi_\pm\rvert.
$$

`PurePhasePair.lean` defines the exact numerator vector and proves its normalized outer product equals the density used in every subsequent calculation. Both matrices are positive and trace one. Both local Bloch vectors vanish, so each individual spin is maximally mixed even though the joint states differ.

## Where the difference sits

Lean computes all nine joint Pauli correlations. The nonzero entries of $T_+$ are $T_{xy}=-1$, $T_{yx}=1$, $T_{zz}=-1$; for $T_-$ the first two signs reverse while $T_{zz}=-1$ remains. Under the paper's orientation convention $c_z=(T_{yx}-T_{xy})/2$, this gives $c_z=+1$ and $c_z=-1$.

The previously proved free-history formula then yields the actual physical first-spin means

$$
a_+(\tau)=(0,0,\sin\tau),\qquad
a_-(\tau)=(0,0,-\sin\tau).
$$

These are full vector histories for the concrete identity first-spin unitary and source exchange evolution. Equal marginals therefore do not imply equal histories. The new `total_slot_conserved` theorem checks that exchange preserves the sum of the two slot polarizations. The second-spin $z$ means are $-\sin\tau$ and $+\sin\tau$, respectively, and total $z$ remains zero.

## Energy and sector populations

The source Hamiltonian is $H=(A/2)\mathsf S-(A/4)I_4$. Lean evaluates the swap expectation of each state as zero. It follows that both mean energies are exactly $-A/4$, for every real $A$. The singlet projector is $(I_4-\mathsf S)/2$ and the complementary triplet projector is $(I_4+\mathsf S)/2$. Lean checks expectation $1/2$ for each projector in each state. The proof does not assign a measured value to $A$.

**Lean source:** `Continuance/SpinReadout/PurePhasePair.lean` · **Verified claim record:** `PUB05/PURE-COMPLEX-PHASE-PAIR` in `claim-registry.json` · **Full proof receipt:** `verification/current-proof-receipt.json`.
