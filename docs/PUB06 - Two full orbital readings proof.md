# PUB06 — two full orbital readings

**Theorem 4.1 is Lean checked** for exact full-vector readings at two nonparallel unit normals. Lean proves single-reading ambiguity, unique two-reading recovery, the exact necessary and sufficient compatibility equation, and the paper's displayed inverse.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 4.1 — Two full orbital readings|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## The actual data map

The tensor space consists of real symmetric trace-free $3\times3$ matrices. The map `fullVectorReadout n` returns the complete vector $Qn$. The map `twoFullReadout n m` returns $(Qn,Qm)$. These definitions use the same matrix-vector multiplication as the manuscript, rather than a dimensionally equivalent proxy.

The space of tensors has dimension five. A single vector reading lands in a three-dimensional space. Rank-nullity leaves a kernel of dimension **at least two** for every normal. For a unit normal, `one_full_readout_surjective_of_unit` proves every proposed vector occurs: choose an independent second normal and a second vector that satisfies the symmetry equation, then use the two-reading existence theorem. Its range has dimension three, so `one_full_readout_kernel_finrank_two_of_unit` gives the written proof's **exact two-dimensional kernel**.

## Compatibility of two readings

For proposed data $(v_1,v_2)$, define

$$C(v_1,v_2)=\ell_1\cdot v_2-\ell_2\cdot v_1.$$

Symmetry of $Q$ gives $\ell_1\cdot Q\ell_2=\ell_2\cdot Q\ell_1$. Lean's `two_full_readout_consistent` proves $C(Q\ell_1,Q\ell_2)=0$ for every pair of normals and every STF tensor. For a unit first normal, `two_full_compatibility_nonzero` shows that $C$ is a genuine nonzero constraint, and `two_full_compatible_data_finrank_five` proves its zero set has dimension five.

The dimension match is paired with a separate **injectivity** proof. Suppose a symmetric trace-free operator $Q$ annihilates two independent normals. Their span lies in the kernel, so rank-nullity makes the range at most one-dimensional. Restrict $Q$ to its range. Its trace equals the trace of $Q$, hence is zero. A trace-zero operator on a space of dimension at most one vanishes, so $Q^2=0$. Symmetry now gives $\lVert Qx\rVert^2=\langle x,Q^2x\rangle=0$ for every $x$, hence $Q=0$. Lean checks each step in `two_full_readout_eq_zero_of_linearIndependent` and `two_full_readout_injective_of_nonparallel`. The nonparallel condition is written exactly as $m\ne c n$ for every real $c$, with the first normal unit and therefore nonzero.

The actual two-vector map lands in the five-dimensional compatible-data space. Since its five-dimensional domain maps injectively there, it is a linear equivalence. `twoFullCompatibleEquiv` records this inverse abstractly, and `two_full_compatible_iff_exists_of_nonparallel` proves that the single displayed symmetry equation is **both necessary and sufficient** for an exact STF preimage. The first normal is assumed unit to show the compatibility functional is nonzero; the theorem does not need the second normal to be unit for this algebraic result.

## The printed inverse

For unit normals $n,m$ with $m\ne cn$ for every real $c$, set $c=n\cdot m$ and $s=\sqrt{1-c^2}$. Lean proves $1-c^2>0$ by identifying it with $\lVert n\times m\rVert^2$; the cross product is nonzero exactly when the normals are independent. Thus $s>0$, and division by $s$ occurs only inside this nonparallel hypothesis.

The source frame is $e_1=n$, $e_2=(m-cn)/s$, $e_3=e_1\times e_2$. `TwoFullFrame.lean` proves $e_1,e_2,e_3$ are orthonormal, the matrix $E$ has these vectors as columns, $E^TE=I$, $Ee_1=n$, and $E(ce_1+se_2)=m$.

Set $p=E^Tv_1$ and $z=E^T(v_2-cv_1)/s$. `printed_coordinate_z_commutes_with_frame` verifies this equals the formal construction that first rotates $v_1,v_2$ and then divides their difference by $s$. In this frame, `printedCoordinateTensor` is exactly the source matrix

$$M=\begin{pmatrix}p_1&p_2&p_3\\p_2&z_2&z_3\\p_3&z_3&-p_1-z_2\end{pmatrix}.$$

Lean proves $M$ is symmetric and trace-free. It computes the compatibility functional in coordinates as $s(z_1-p_2)$, so the source equation is equivalent to $p_2=z_1$ because $s\ne0$. It then directly multiplies $M$ by both coordinate normals and recovers the two vectors. `rotated_stf` proves that $Q=EME^T$ remains STF; `rotated_stf_readout` and `two_full_printed_inverse_readout` prove its physical readings are exactly $(v_1,v_2)$. This is a constructive inverse, not merely a dimension argument.

## Evidence and next proof step

`Continuance/OrbitalQuadrupole/TwoFullReadings.lean`, `TwoFullCoordinateInverse.lean`, `TwoFullRotatedInverse.lean`, `TwoFullFrame.lean`, and `OneFullRank.lean` contain the integrated proof. `verification/current-proof-receipt.json` records the full build, source binding and transitive axiom audit after this batch. The result assumes exact readings and unit normals, as established in the paper's model; numerical conditioning belongs to Proposition 4.2. No observational validation or finite-precision guarantee is inferred from this algebraic theorem.
