# PUB06 — normalized secular channels

**Proposition 2.1 is partial.** The normalized-channel algebra, exact weighted angular integral and averaged-Hamiltonian directional derivative are Lean checked. The connection from the exterior force to the secular dynamics remains open.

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

With the supplied frame identity $uu^T+vv^T=I-nn^T$, the proposed true-anomaly expression therefore equals

$$
\frac{I-nn^T}{2a^3(1-e^2)^{3/2}}.
$$

Contracting the frame identity with a trace-free $Q$ gives

$$
\sum_{i,j}Q_{ij}(u_i u_j+v_i v_j)=-n^TQn.
$$

The Kepler period and the substitution $dt=r^2df/h$ still need to be connected to the physical time average. The formal integral is not yet a theorem about that time average.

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

The proof expands the quadratic numerator, differentiates the square-root length and fifth-power denominator, and applies the quotient rule. Symmetry of $Q$ is explicit. The coefficient $k$ is held fixed during differentiation.

Lean then checks

$$
g\times(hn)=h\left(-\frac{2C}{h}n\times Qn\right),
\qquad n^Tg=-\frac{3C}{h}n^TQn.
$$

Identifying these expressions with the physical angular-momentum and intrinsic eccentricity-vector rates still requires the dynamics bridge below.

## Formal correspondence

| Source obligation | Current evidence |
| --- | --- |
| Positive orbital constants | `orbit_constants_positive` |
| Transverse matrix and complete vector | `plane_projection_matrix`, `full_readout_reconstruction` |
| Printed normalization and signs | `normalize_model_plane_rate`, `normalize_model_apsidal_rate`, `normalized_channels_of_model` |
| Weighted angular integral | `angular_moment_primitive_hasDerivAt`, `weighted_radial_angular_moment` |
| Proposed radial tensor and trace-free contraction | `true_anomaly_moment_entry`, `trace_free_plane_contraction` |
| Averaged energy derivative | `momentum_energy_directional_derivative` |
| Generator components | `rotation_generator_plane_rate`, `rotation_generator_apsidal_rate` |
| Actual Kepler time averaging and frame assembly | Pending |
| Physical rotation bracket and intrinsic apsidal interpretation | Pending |

Sources are `Continuance/OrbitalQuadrupole/Readout.lean`, `OrbitAverage.lean` and `AveragedHamiltonian.lean` in `/home/joe/Work/continuance-proof-packages`. The current build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`.

## Next proof obligations

1. Connect the source radius, period, angular momentum and time Jacobian to the proved angular integral; construct the required orbital-frame identity from an orthonormal frame.
2. Derive the angular-momentum and eccentricity-vector secular rotation law from the adopted averaged Hamiltonian, including the intrinsic in-plane rate and its nonsingular coordinate expression.

The supplied force-integration checks remain computational evidence. They do not close these unrestricted formal obligations or validate the leading approximation against physical measurements.
