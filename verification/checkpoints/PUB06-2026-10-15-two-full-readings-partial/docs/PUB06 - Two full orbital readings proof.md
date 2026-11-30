# PUB06 — two full orbital readings

**Theorem 4.1 is partial.** Lean checks the single-reading ambiguity and the symmetry constraint on two readings. Recovery from two nonparallel normals, sufficiency of the constraint, and the displayed inverse remain open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 4.1 — Two full orbital readings|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## The actual data map

The tensor space consists of real symmetric trace-free $3\times3$ matrices. The map `fullVectorReadout n` returns the complete vector $Qn$. The map `twoFullReadout n m` returns $(Qn,Qm)$. These definitions use the same matrix-vector multiplication as the manuscript, rather than a dimensionally equivalent proxy.

The space of tensors has dimension five. A single vector reading lands in a three-dimensional space. Rank-nullity therefore leaves a kernel of dimension **at least two** for every normal; `one_full_readout_kernel_finrank_ge_two` and `one_full_readout_not_injective` prove this without assuming the normal is unit. This establishes the source's claim that one full vector cannot determine every tensor. The exact dimension two for a unit normal has not yet been proved here.

## Compatibility of two readings

For proposed data $(v_1,v_2)$, define

$$C(v_1,v_2)=\ell_1\cdot v_2-\ell_2\cdot v_1.$$

Symmetry of $Q$ gives $\ell_1\cdot Q\ell_2=\ell_2\cdot Q\ell_1$. Lean's `two_full_readout_consistent` proves $C(Q\ell_1,Q\ell_2)=0$ for every pair of normals and every STF tensor. For a unit first normal, `two_full_compatibility_nonzero` shows that $C$ is a genuine nonzero constraint, and `two_full_compatible_data_finrank_five` proves its zero set has dimension five.

This dimension match alone does **not** prove that every compatible data pair comes from a tensor. The missing step is injectivity of `twoFullReadout` for nonparallel normals. Once that is established, its image lies in the five-dimensional compatibility space and has the same dimension, proving sufficiency and yielding an abstract linear inverse. The manuscript's explicit orthonormal-basis formula requires a separate exact correspondence proof, including $s>0$ and the excluded parallel boundary.

## Evidence and next proof step

`Continuance/OrbitalQuadrupole/TwoFullReadings.lean` contains the integrated declarations. `verification/current-proof-receipt.json` records the full build and transitive axiom audit after this batch. The next proof should show that a symmetric trace-free operator annihilating two independent normals is zero: symmetry confines its image to the one-dimensional orthogonal complement, and trace freedom kills that remaining action. Then check the paper's formula directly, with compatibility as its only data condition.
