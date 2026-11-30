# PUB06 — isotropic plane-turn reconstruction

**Theorem 5.1 is partial.** Lean checks the six printed axes, their exact moments, the $6/5$ plane-readout identity and the $5/6$ inverse. The tangent-noise covariance and universal six-plane optimality clauses remain open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 5.1 — Isotropic plane-turn reconstruction|Source theorem]] · [[PUB06 - Proof Package|Paper proof map]].

## The six axes

The source lists the directions $(0,1,\varphi),(0,1,-\varphi),(1,\varphi,0),(1,-\varphi,0),(\varphi,0,1),(\varphi,0,-1)$, divided by $\sqrt{1+\varphi^2}$, with $\varphi=(1+\sqrt5)/2$. `icoPrintedRawAxis` records that order. `ico_axis_matches_printed_normalization` proves the working `icoAxis` list is exactly its normalized form, using positive coordinate magnitudes and $\varphi^2=\varphi+1$.

`ico_axis_unit` checks every length. `ico_second_moment` proves $\sum_i n_i n_i^T=2I_3$. `ico_fourth_moment` checks all 81 coordinate instances of

$$\sum_i n_{ia}n_{ib}n_{ic}n_{id}=\frac25(\delta_{ab}\delta_{cd}+\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}).$$

The proof reduces these identities to $u^2+v^2=1$, $u^2v^2=1/5$ and $u^4+v^4=3/5$, where $u,v$ are the positive normalized coordinate magnitudes.

## Exact readout and inverse

For every symmetric trace-free $Q$, `ico_full_vector_energy` derives $\sum_i\lVert Qn_i\rVert^2=2\operatorname{tr}(Q^2)$ from the second moment. `ico_longitudinal_energy` proves $\sum_i(n_i^TQn_i)^2=(4/5)\operatorname{tr}(Q^2)$. `plane_reading_energy_split` subtracts the longitudinal component of each unit-normal vector reading. Consequently `ico_plane_reading_tight_frame` proves

$$\sum_i\lVert (I-n_i n_i^T)Qn_i\rVert^2=\frac65\operatorname{tr}(Q^2).$$

`ico_plane_pair_frobenius` polarizes this identity: the Euclidean pairing of two six-plane readouts is $6/5$ times the Frobenius pairing of their tensors. `planeSymOuter` implements $\operatorname{sym}(yn^T)=(yn^T+ny^T)/2$. A tangent $y$ gives an STF tensor, and `plane_sym_outer_adjoint_tangent` proves the adjoint pairing with the actual plane reading. `ico_exact_reconstruction` and `ico_printed_inverse` then prove, for every STF $Q$,

$$Q=\frac56\sum_{i=1}^{6}\operatorname{sym}(y_i n_i^T),\qquad y_i=(I-n_i n_i^T)Qn_i.$$

## Open clauses

The source also states a coordinate covariance of $(5/6)\sigma^2I_5$ under equal independent isotropic tangent noise. This needs an explicit covariance model and a Lean proof for the reconstructed estimator. Its E-optimality claim needs a universal information-trace bound across all six-unit-normal designs. The checked tight frame supplies the attainment case, but neither open clause is relabelled as proved. Real observational errors and independent specialist review remain separate.

Integrated Lean module: `Continuance/OrbitalQuadrupole/IcosahedralMoments.lean`. The current verifier receipt records the full build, statement binding and transitive axiom audit; this page supplies a readable source-to-proof map.
