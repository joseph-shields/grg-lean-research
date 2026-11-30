# PUB06 — positive-source realization

**Lemma 2.2 is partial as a proof package.** Lean checks a constructive finite positive source on a sphere: 18 point masses realize every sufficiently small symmetric trace-free tensor direction, with fixed total mass and zero dipole. The manuscript's displayed *continuous* density and its sphere fourth-moment integral remain to be checked.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Lemma 2.2 — Positive-source realization|Source lemma]] · [[PUB06 - Proof Package|Paper proof map]].

## Finite construction

Take nine unit directions: the three coordinate axes and, for each pair of axes, the two normalized sum and difference directions. Put equal masses at the two antipodal points of each direction on a sphere of radius $R>0$. If the pair's total mass is $w_k$, each point has mass $w_k/2$.

For a symmetric trace-free $A$, total mass $M>0$, and amplitude $\epsilon$, set $K=2M\epsilon/15$. The three axis-pair weights are $M/9+K A_{ii}$. The two diagonal-pair weights for axes $i<j$ are $M/9+K A_{ij}$ and $M/9-K A_{ij}$. The nine unperturbed weights $M/9$ have an isotropic second moment. The signed changes give the five entries of $A$ exactly.

Lean proves each direction has unit length, hence each point lies at radius $R$. Antipodal equality cancels the dipole pair by pair. Trace freedom makes the total pair mass $M$. With

$$Q=GR^2\sum_{k=1}^{9}w_k\left(d_kd_k^T-\frac I3\right),$$

the exact finite sum is

$$Q=GR^2 K A=\frac{2GMR^2\epsilon}{15}A.$$

The Lean theorem `finite_positive_source_local` supplies an explicit open amplitude neighborhood. Writing $B=\sum_{i,j}|A_{ij}|$, it takes $\delta=1/[2(1+B)]>0$. For every $|\epsilon|<\delta$, all 18 point masses are strictly positive; the mass, dipole and moment identities hold. This is a concrete finite proof of the lemma's existential source claim when a positive mass distribution may be atomic.

## Remaining source correspondence

The manuscript chooses a density per solid angle,

$$\sigma(n)=\frac{M}{4\pi}[1+\epsilon n^T A n],$$

and evaluates a continuous sphere integral to obtain the same quadrupole coefficient. The finite source does not establish that density's normalization, zero dipole or fourth-moment identity. Those printed calculation steps remain open. A reader who requires a strictly positive continuous surface density should use this proof package as **partial** until that integral is formalized.

## Lean evidence

`Continuance/OrbitalQuadrupole/PositiveSource.lean` contains `finite_sphere_directions_unit`, `finite_sphere_weights_pos`, `finite_sphere_total_mass`, `finite_sphere_moment_eq`, `finite_sphere_pair_radius`, `finite_sphere_total_dipole`, `finite_sphere_small_perturbations` and `finite_positive_source_local`. The build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`.

## Next proof obligation

Formalize the manuscript's normalized surface measure and its second/fourth spherical moments, then derive its exact displayed $\sigma$ formula and update Lemma 2.2's status after source correspondence review.
