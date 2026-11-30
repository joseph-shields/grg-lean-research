# PUB06 — normalized secular channels

**Proposition 2.1 is partial.** Lean now derives both weighted secular rates directly from the force and assembles the normalized channels. The actual history derivatives, conic momentum/eccentricity record, exact apsidal angular integral and its physical-force binding are checked. Construction of the physical Kepler clock and the nonsingular orbital-angle coordinate expression remain open.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 2.1 — Normalized secular channels|Source statement]] · [[PUB06 - Proof Package|Paper proof map]].

## Objects and assumptions

The source tensor $Q$ is a real symmetric trace-free $3\times3$ matrix. The orbital normal $n$ has unit length. For $\mu>0$, $a>0$ and $0\le e<1$, the source constants are

$$
h=\sqrt{\mu a(1-e^2)},\qquad
C=\frac{3}{4a^3(1-e^2)^{3/2}}.
$$

Lean proves $h>0$ and $C>0$, so their normalization denominators cannot vanish. A physical apsidal reading additionally requires $e>0$; no periapsis observation is assigned to an exactly circular orbit.

The force averages evaluate the perturbing acceleration at the unperturbed Kepler conic and use its areal-law time weight. Averaging those instantaneous responses gives the adopted leading-order quadrupole model. The local history derivative identities are exact under their displayed Newton-law hypotheses. Bounds for full perturbed trajectories and truncation error remain separate physical-model obligations.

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

`normalized_channels_of_model` states those rate hypotheses explicitly. It verifies their algebraic consequences. Sections 6–8 now discharge those hypotheses for the literal weighted force integrals; the physical clock and coordinate bridges remain separate.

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

The direct force averages below reproduce both generator formulas. This route proves the rate formulas without requiring an additional Poisson-bracket hypothesis. The actual time-clock and orbital-angle coordinate bridges remain open.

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

The following steps evaluate the torque and eccentricity-vector force averages, rather than assuming their secular values.

## 6. Direction normalization and the actual plane derivative

For a differentiable vector history with $X(t)=rw$, $r>0$, $w^Tw=1$ and $\dot X(t)=d$, Lean proves

$$
\frac{d}{dt}\frac{X}{|X|}=\frac{1}{r}(I-ww^T)d.
$$

For actual position and velocity histories satisfying the adopted Newton equation, the central acceleration exerts zero torque. Lean derives

$$
\dot H=x\times F_Q(x),\qquad
\dot n=\frac{1}{h}(I-nn^T)\dot H.
$$

The literal torque integral, divided by $h$, evaluates to

$$
\frac{1}{hT}\int_0^{2\pi}
 x\times F_Q(x)\,\frac{r^2}{h}\,df
=-\frac{2C}{h}\,n\times Qn.
$$

Its longitudinal component is therefore zero. Lean proves that the fixed transverse projection commutes with integration, so removing the instantaneous longitudinal torque before averaging gives this same plane rate. Zero instantaneous longitudinal torque is not assumed.

## 7. The eccentricity-vector derivative comes from the force

For the adopted monopole parameter $\mu$, the eccentricity record is

$$
E=\frac{v\times(x\times v)}{\mu}-\frac{x}{|x|}.
$$

Lean differentiates this expression for actual differentiable histories under monopole plus additional acceleration $F$. The central term cancels the radial-direction derivative, leaving

$$
\dot E=\frac{F\times H+v\times(x\times F)}{\mu}.
$$

No secular rate is an input to this identity. On the explicit source conic,

$$
x=r(u\cos f+v_{\!\rm frame}\sin f),\qquad
v=\frac{\mu}{h}[-u\sin f+v_{\!\rm frame}(e+\cos f)],
$$

Lean proves $x\times v=h(u\times v_{\!\rm frame})$ and $E=eu$. The frame's second unit vector is written as $v_{\!\rm frame}$ here to distinguish it from the orbital velocity.

For an oriented orthonormal frame $n=u\times v_{\!\rm frame}$ and $e>0$, the intrinsic direction rate is

$$
n^T\left[u\times\frac{(I-uu^T)\dot E}{e}\right]
=\frac{v_{\!\rm frame}^T\dot E}{e}.
$$

This connects the normalized eccentricity direction to the scalar component used in the force integral.

## 8. The apsidal average and both normalized channels

Set $U=u^TQu$, $V=v_{\!\rm frame}^TQv_{\!\rm frame}$ and $W=u^TQv_{\!\rm frame}$. Substituting the proved force and conic data into the intrinsic-rate integrand gives a polynomial $P$ in $\cos f,\sin f$, divided by

$$
e\mu T[a(1-e^2)]^2.
$$

The binding to that literal force integrand is itself Lean checked. The polynomial is reduced using $\sin^2f+\cos^2f=1$ and integrated exactly:

$$
\int_0^{2\pi}P\,df=\frac{9\pi e}{2}(U+V).
$$

Mixed sine terms and odd cosine powers cancel. The remaining second and fourth cosine moments are $\pi$ and $3\pi/4$. Trace freedom gives $U+V=-n^TQn$, and the checked orbital constants give

$$
\left\langle\dot\varpi_{\rm int}\right\rangle
=-\frac{3C}{h}\,n^TQn.
$$

`force_averaged_normalized_channels` now assembles both literal weighted force averages into the printed readings $y_n,s_n$ and the reconstruction $y_n+s_nn=Qn$. It assumes symmetry, trace freedom, ordinary orthonormality, $\mu,a>0$ and $0<e<1$. It assumes no secular-rate formula.

These are the checked areal-law weighted integrals. Constructing the actual Kepler clock with the stated period, then applying the checked time-change theorem, remains a distinct open obligation. The coordinate identity $\dot\omega+\cos i\,\dot\Omega$ also remains open.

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
| Actual direction/eccentricity history derivatives | `angular_normal_hasDerivAt`, `eccentricity_vector_hasDerivAt` |
| Source conic momentum and eccentricity record | `kepler_position_cross_velocity`, `kepler_eccentricity_vector` |
| Literal projected torque average | `mean_plane_velocity_eq` |
| Exact apsidal polynomial and physical-force binding | `apsidal_angular_polynomial_integral`, `apsidal_force_integrand_polynomial` |
| Literal intrinsic apsidal average | `mean_apsidal_force_eq` |
| Assembly of both derived channels | `force_averaged_normalized_channels` |
| Construction of actual Kepler clock | Pending |
| Nonsingular orbital-angle coordinate expression | Pending |

Sources are in `Continuance/OrbitalQuadrupole/` within `/home/joe/Work/continuance-proof-packages`: the earlier readout/average/force modules plus `OrbitalKinematics.lean`, `KeplerKinematics.lean`, `SecularPlane.lean`, `ApsidalAngularIntegral.lean` and `ApsidalForce.lean`. The current build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`.

## Next proof obligations

1. Construct the actual Kepler time parameterization and its period, then discharge the clock hypotheses of the checked time-change theorem.
2. Prove the intrinsic direction rate equals $\dot\omega+\cos i\,\dot\Omega$ in nonsingular orbital coordinates.

The supplied force-integration checks remain computational evidence. They do not close these unrestricted formal obligations or validate the leading approximation against physical measurements.
