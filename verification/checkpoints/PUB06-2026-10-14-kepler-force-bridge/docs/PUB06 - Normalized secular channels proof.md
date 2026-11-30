# PUB06 — normalized secular channels

**Proposition 2.1 is partial.** The normalized-channel algebra, Kepler weighting, orbital frame, exact potential average, Hamiltonian derivative and exterior force/torque identities are Lean checked. Construction of the physical Kepler clock and the secular eccentricity-vector dynamics remains open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 2.1 — Normalized secular channels|Source statement]] · [[PUB06 - Proof Package|Paper proof map]].

## Objects and assumptions

The source tensor $Q$ is a real symmetric trace-free $3\times3$ matrix. The orbital normal $n$ has unit length. For $\mu>0$, $a>0$ and $0\le e<1$, the source constants are

$$
h=\sqrt{\mu a(1-e^2)},\qquad
C=\frac{3}{4a^3(1-e^2)^{3/2}}.
$$

Lean proves $h>0$ and $C>0$, so their normalization denominators cannot vanish. A physical apsidal reading additionally requires $e>0$; no periapsis observation is assigned to an exactly circular orbit.

## 1. The two readings assemble into one vector

Define the transverse projection and longitudinal reading by

$$
P_n v=v-(n^Tv)n,\qquad
y_n=P_nQn,\qquad s_n=n^TQn.
$$

Lean proves the exact matrix identity $P_n=I-nn^T$, the tangency $n^TP_nv=0$, and

$$
y_n+s_n n=Qn.
$$

It also proves $y_n=0$ exactly when $Qn=s_n n$. This is the eigenvector condition used in the later plane-turn kernel theorem; that theorem's graph and dimension calculation remain separate pending results.

## 2. Normalization has the printed sign and scale

For rates satisfying the stated leading secular model,

$$
\dot n=-\frac{2C}{h}\,n\times Qn,
\qquad
\dot\varpi_{\rm int}=-\frac{3C}{h}\,n^TQn,
$$

Lean checks the vector triple product and all cancellations to obtain

$$
\frac{h}{2C}\,n\times\dot n=y_n,
\qquad
-\frac{h}{3C}\dot\varpi_{\rm int}=s_n.
$$

`normalized_channels_of_model` states those rate hypotheses explicitly. It verifies the consequences of the model; it does not derive the hypotheses from the force.

## 3. The angular integral is exact

In an orthonormal orbital plane, let

$$
\widehat r(f)=u\cos f+v\sin f.
$$

Lean proves that this radial vector is unit and, for every pair of coordinates $i,j$ and every real $e$,

$$
\int_0^{2\pi}(1+e\cos f)\widehat r_i(f)\widehat r_j(f)\,df
=\pi(u_i u_j+v_i v_j).
$$

An explicit trigonometric antiderivative is differentiated and evaluated at both endpoints. The terms proportional to $e$ cancel. This is a kernel-checked integral identity, independent of numerical quadrature.

Lean now derives $uu^T+vv^T=I-nn^T$ from ordinary orthonormality of $u,v,n$. The angular expression therefore equals

$$
\frac{I-nn^T}{2a^3(1-e^2)^{3/2}}.
$$

Contracting the frame identity with a trace-free $Q$ gives

$$
\sum_{i,j}Q_{ij}(u_i u_j+v_i v_j)=-n^TQn.
$$

The source's Kepler radius and period are

$$
r(f)=\frac{a(1-e^2)}{1+e\cos f},\qquad
T=2\pi\sqrt{a^3/\mu}.
$$

Lean proves $r(f)>0$ for every $f$ and $T>0$, then proves the exact time-weight identity

$$
\frac{1}{r^3}\frac{r^2}{hT}
=\frac{1+e\cos f}{2\pi a^3(1-e^2)^{3/2}}.
$$

Consequently the radial tensor integral with the areal-law Jacobian $r^2/h$ is the printed tensor average. Finite contraction commutes with the integral, giving the literal quadrupole-potential integral

$$
\int_0^{2\pi}-\frac{3}{2r^3}\widehat r^TQ\widehat r\,
\frac{r^2}{hT}\,df=Cn^TQn.
$$

`kepler_time_average_of_clock` also proves the change of variables to an actual time integral for a clock with derivative $r^2/h$, endpoints $0,T$, and a continuous density matching the radial tensor along that clock. Those hypotheses are displayed. Constructing that physical clock from the Kepler motion, rather than assuming its derivative and endpoints, remains open.

## 4. The Hamiltonian derivative is derived

For angular-momentum vector $H$, define

$$
\mathcal H(H)=k\frac{H^TQH}{|H|^5}.
$$

At $H=hn$ with $h>0$ and fixed $k=Ch^3$, Lean proves the derivative along every direction $d$:

$$
\left.\frac{d}{dt}\mathcal H(hn+td)\right|_{t=0}
=g^Td,
\qquad
g=\frac{C}{h}\left[2Qn-5(n^TQn)n\right].
$$

The proof expands the quadratic numerator, differentiates the square-root length and fifth-power denominator, and applies the quotient rule. Symmetry of $Q$ is explicit. Lean additionally proves

$$
Ch^3=\frac{3[\sqrt{\mu a}]^3}{4a^3},
$$

which is independent of eccentricity at fixed $\mu,a$. `kepler_energy_directional_derivative` binds the derivative to that source coefficient; holding $k$ fixed is justified by the orbital constants.

Lean then checks

$$
g\times(hn)=h\left(-\frac{2C}{h}n\times Qn\right),
\qquad n^Tg=-\frac{3C}{h}n^TQn.
$$

Identifying these expressions with the physical angular-momentum and intrinsic eccentricity-vector rates still requires the dynamics bridge below.

## 5. The exterior force is a proved gradient

The quadrupole potential and its candidate acceleration are

$$
\Phi_Q(x)=-\frac{3x^TQx}{2|x|^5},\qquad
F_Q(x)=\frac{3Qx}{|x|^5}-\frac{15(x^TQx)x}{2|x|^7}.
$$

For every unit $w$, radius $r>0$ and direction $d$, Lean proves

$$
\left.\frac{d}{dt}\Phi_Q(rw+td)\right|_{t=0}=-F_Q(rw)^Td.
$$

Thus the force formula is derived from the potential. The radial part contributes zero torque, and Lean checks

$$
(rw)\times F_Q(rw)=\frac{3}{r^3}\,w\times Qw.
$$

The orbital average of this torque and the eccentricity-vector perturbation still need to be assembled into the final secular-rate theorem. The checked force identities alone do not establish that theorem.

## Formal correspondence

| Source obligation | Current evidence |
| --- | --- |
| Positive orbital constants | `orbit_constants_positive` |
| Transverse matrix and complete vector | `plane_projection_matrix`, `full_readout_reconstruction` |
| Printed normalization and signs | `normalize_model_plane_rate`, `normalize_model_apsidal_rate`, `normalized_channels_of_model` |
| Weighted angular integral | `angular_moment_primitive_hasDerivAt`, `weighted_radial_angular_moment` |
| Orbital frame and radius/period weighting | `orthonormal_orbital_frame_identity`, `orbit_radial_time_weight`, `kepler_weighted_moment_entry` |
| Literal potential average and trace-free contraction | `mean_potential_integral_eq`, `trace_free_plane_contraction` |
| Conditional actual time integral | `kepler_time_average_of_clock`; clock hypotheses remain explicit |
| Averaged energy derivative | `momentum_energy_directional_derivative` |
| Source coefficient and its derivative binding | `orbit_scale_momentum_cube`, `kepler_energy_directional_derivative` |
| Generator components | `rotation_generator_plane_rate`, `rotation_generator_apsidal_rate` |
| Exterior force and torque | `quadrupole_potential_directional_derivative`, `quadrupole_torque_on_ray` |
| Construction of actual Kepler clock | Pending |
| Physical rotation bracket and intrinsic apsidal interpretation | Pending |

Sources are `Continuance/OrbitalQuadrupole/Readout.lean`, `OrbitAverage.lean`, `AveragedHamiltonian.lean`, `KeplerAverage.lean` and `QuadrupoleForce.lean` in `/home/joe/Work/continuance-proof-packages`. The current build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`.

## Next proof obligations

1. Construct the actual Kepler time parameterization and its period, then discharge the clock hypotheses of the checked time-change theorem.
2. Assemble the physical secular rates from the proved force/torque and orbital averages, or from a derived angular-momentum/eccentricity-vector rotation law. Include the intrinsic in-plane rate and its nonsingular coordinate expression.

The supplied force-integration checks remain computational evidence. They do not close these unrestricted formal obligations or validate the leading approximation against physical measurements.
