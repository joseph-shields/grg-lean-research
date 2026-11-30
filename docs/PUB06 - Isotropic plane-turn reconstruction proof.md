# PUB06 — isotropic plane-turn reconstruction

**Theorem 5.1 is Lean checked under its stated mathematical model.** The proof covers the six printed axes, the exact $6/5$ reading identity, the $5/6$ inverse, isotropic tangent-noise covariance and optimal weakest-direction sensitivity among six plane measurements.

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

## Noise covariance

`ico_noisy_reconstruction` applies the same $5/6$ inverse to true readings plus tangent errors. It identifies the tensor error exactly as `icoNoiseTensor`. This prevents the covariance calculation from silently using a different estimator.

`IcoTangentCovariance` states the second-moment consequence of equal independent isotropic tangent errors: readings on distinct axes have zero cross-covariance; on one axis the covariance is $\sigma^2$ times the tangent projection. `ico_covariance_transport_isotropic` proves from this covariance table, for any STF tensors $Q,R$, that the reconstructed covariance pairing is

$$\operatorname{Cov}(\langle Q,\widehat Q-Q\rangle_F,\langle R,\widehat Q-Q\rangle_F)=\frac56\sigma^2\langle Q,R\rangle_F.$$

Thus every Frobenius-orthonormal five-coordinate frame has covariance matrix $(5/6)\sigma^2I_5$. `ico_finite_noise_covariance_theorem` also constructs this statement from a normalized finite probability model with centered tangent errors. The covariance-table theorem applies to any noise law with the stated finite second moments; Lean assumes the covariance identity directly rather than encoding probabilistic independence as a separate predicate.

## Six-plane optimality

`one_plane_information_trace` proves that one unit-normal plane has information trace one on the five-dimensional Frobenius STF space. For any six unit normals, `six_plane_information_trace` makes the total trace six. Hence `six_plane_weakest_direction_le_mean` finds a unit STF direction whose squared reading sensitivity is at most $6/5$. The printed six axes have sensitivity exactly $6/5$ in every unit direction by `ico_plane_reading_tight_frame`. `ico_six_plane_e_optimality` combines these bounds, proving the source E-optimality statement.

This is an exact algebraic and second-moment result. Real observational errors, a source-level probability theory of independence and independent specialist review remain separate.

Integrated Lean modules: `IcosahedralMoments.lean`, `IcosahedralCovariance.lean` and `IcosahedralOptimality.lean` under `Continuance/OrbitalQuadrupole/`. The current verifier receipt records the full build, statement binding and transitive axiom audit; this page supplies a readable source-to-proof map.
