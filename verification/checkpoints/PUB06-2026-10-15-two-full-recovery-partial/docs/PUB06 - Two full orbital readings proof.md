# PUB06 — two full orbital readings

**Theorem 4.1 is partial.** Lean checks single-reading ambiguity, unique recovery from two nonparallel normals, and the exact necessary and sufficient compatibility equation. The displayed coordinate inverse remains open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 4.1 — Two full orbital readings|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## The actual data map

The tensor space consists of real symmetric trace-free $3\times3$ matrices. The map `fullVectorReadout n` returns the complete vector $Qn$. The map `twoFullReadout n m` returns $(Qn,Qm)$. These definitions use the same matrix-vector multiplication as the manuscript, rather than a dimensionally equivalent proxy.

The space of tensors has dimension five. A single vector reading lands in a three-dimensional space. Rank-nullity therefore leaves a kernel of dimension **at least two** for every normal; `one_full_readout_kernel_finrank_ge_two` and `one_full_readout_not_injective` prove this without assuming the normal is unit. This establishes the source's claim that one full vector cannot determine every tensor. The exact dimension two for a unit normal has not yet been proved here.

## Compatibility of two readings

For proposed data $(v_1,v_2)$, define

$$C(v_1,v_2)=\ell_1\cdot v_2-\ell_2\cdot v_1.$$

Symmetry of $Q$ gives $\ell_1\cdot Q\ell_2=\ell_2\cdot Q\ell_1$. Lean's `two_full_readout_consistent` proves $C(Q\ell_1,Q\ell_2)=0$ for every pair of normals and every STF tensor. For a unit first normal, `two_full_compatibility_nonzero` shows that $C$ is a genuine nonzero constraint, and `two_full_compatible_data_finrank_five` proves its zero set has dimension five.

The dimension match is paired with a separate **injectivity** proof. Suppose a symmetric trace-free operator $Q$ annihilates two independent normals. Their span lies in the kernel, so rank-nullity makes the range at most one-dimensional. Restrict $Q$ to its range. Its trace equals the trace of $Q$, hence is zero. A trace-zero operator on a space of dimension at most one vanishes, so $Q^2=0$. Symmetry now gives $\lVert Qx\rVert^2=\langle x,Q^2x\rangle=0$ for every $x$, hence $Q=0$. Lean checks each step in `two_full_readout_eq_zero_of_linearIndependent` and `two_full_readout_injective_of_nonparallel`. The nonparallel condition is written exactly as $m\ne c n$ for every real $c$, with the first normal unit and therefore nonzero.

The actual two-vector map lands in the five-dimensional compatible-data space. Since its five-dimensional domain maps injectively there, it is a linear equivalence. `twoFullCompatibleEquiv` records this inverse abstractly, and `two_full_compatible_iff_exists_of_nonparallel` proves that the single displayed symmetry equation is **both necessary and sufficient** for an exact STF preimage. The first normal is assumed unit to show the compatibility functional is nonzero; the theorem does not need the second normal to be unit for this algebraic result.

The manuscript's **explicit** Gram-Schmidt inverse is not yet bound to this equivalence. Its $s=\sqrt{1-c^2}$ denominator, matrix entries and both substitution identities require a separate exact proof; the parallel boundary must remain excluded. The exact two-dimensional kernel count for one unit normal, asserted in the written proof, also remains to be checked, though the numbered statement's insufficiency claim is proved.

## Evidence and next proof step

`Continuance/OrbitalQuadrupole/TwoFullReadings.lean` contains the integrated declarations. `verification/current-proof-receipt.json` records the full build and transitive axiom audit after this batch. The next proof should construct the paper's orthonormal frame and printed matrix, prove the $s>0$ boundary condition and verify it reproduces both full vectors under exactly the compatibility equation.
