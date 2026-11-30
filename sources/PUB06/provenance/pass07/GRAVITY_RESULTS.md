---
title: "One Source, Several Gravitational Readings"
subtitle: "Continuance — Gravity, Cosmology and Planetary Mechanisms · Pass 07"
author: "Joseph Shields · Research development with Astra"
date: "10 October 2026 · Author-review version 0.1"
lang: en-AU
---

# Result and scope

This pass continues the existing gravitational programme from its actual sources. The connected-response derivation, its conditional coefficient branch, the Simplics delay–angle comparison and the negative S301 quadrupole forecast are preserved. The new work asks what a gravitational observation must retain in order to identify one common source rather than independently adjust each successful readout.

The central construction is **quadrupole recovery from orbital-plane and apsidal motion**. We derive the precise null space of the plane-turn measurements, identify when additional planes add genuinely new information, and exhibit a balanced six-plane design with no weak tensor direction under its stated equal-noise model. An independent near-circular planetary construction recovers monopole, quadrupole and a uniform acceleration term, then detects and repairs an omitted fourth multipole using a second orbit radius. The final branch audits the archived cosmological code at the variable and parameter boundary.

The deliverables have different statuses. The new finite-dimensional results have explicit proofs and 34 executable test methods. Eight inherited commands completed successfully, including a cache-backed S301 analysis; that replay is not a newly integrated nonlinear multi-star inference. CAMB transfer evolution could not be executed in this runtime. Its parameter assignments and a corrected continuity identity have been checked, while the optional CAMB driver remains unintegrated. No new astronomical measurement, detection, cosmological fit or public repository release is claimed.

No historical-priority claim is made for the elementary tensor and inverse formulas. The orbit perturbation, epicyclic and cosmological continuity frameworks are established mathematics and physics. Their task-specific assembly and the explicit retention/recovery controls are the work of this pass.

# 1. The recovered gravitational chain

## 1.1 Connected response is not already nonlinear gravity

The August derivation distinguishes the source-dependent connected term from ordinary mutual information. For a shared Gaussian response with kernel $K$, the connected generating-functional contribution is

$$
W^{\rm conn}[J_A,J_B]=J_AK^{-1}J_B.
$$

Its distance dependence supplies a linear interaction. The source then obtains direct vertices by Legendre amputation. At third order,

$$
\Gamma^{(3)}_{ABC}
=-K_{AA'}K_{BB'}K_{CC'}C^{(3)}_{A'B'C'}.
$$

A strictly Gaussian model has no connected cubic cumulant and therefore does not supply the gravitational self-coupling by that route. The source's nonlinear conclusion additionally uses one positive-residue massless spin-two sector, local leading two-derivative dynamics, universal coupling and the compatible Ward hierarchy. Its classical infrared endpoint is the Einstein action under those conditions. These are actual links in the inherited chain, not premises silently supplied by a new plot. [S1; P1]

Five unchanged source programs were executed in an isolated working copy. They check finite connected-response identities, coefficient calculations, causal-order invariances and model examples. Their successful execution does not independently certify every field-theoretic existence claim, a quantum continuum limit, or the physical realization of the microscopic selection conditions.

## 1.2 The coefficient and orbital branches remain distinct

The final refined source derives a conditional numerical coefficient from the golden share, root-record rule and observer normalization. With the stipulated physical calibration and cosmological routing, its script returns $H_0\simeq67.3617164\;\mathrm{km\,s^{-1}\,Mpc^{-1}}$. That is a result of that declared coefficient model, not an independent measured Hubble constant. Its small propagated numerical uncertainty does not quantify uncertainty in the representation and routing premises. [S1]

The S301 work takes a different job: fit lower-order gravitational channels and an independent quadrupole, then test the Kerr relation. The recovered analysis retains a negative result: the stipulated single-star data programme is not sufficiently informative for its general quadrupole comparison. Repeating exact algebra does not remove that measurement limitation. [S2]

The new construction below specifies the missing directional information at the ideal secular-readout level. It does not replace the still-required joint orbit, spin, environmental and instrument inference.

# 2. The source shape that orbit turns can read

## 2.1 A physical source tensor

Take a stationary compact source with gravitational parameter $\mu=GM$ and a small, fixed quadrupole. In an inertial source-centred frame write

$$
\Phi(\boldsymbol x)=-\frac{\mu}{r}
-\frac{3}{2r^5}\boldsymbol x^TQ\boldsymbol x,
\qquad Q=Q^T,\quad\operatorname{tr}Q=0.
\tag{1}
$$

Here $r=|\boldsymbol x|$. The tensor $Q$ includes the gravitational constant and has units length$^5$/time$^2$. It contains five independent real coefficients. We use the leading secular effect of the quadrupole on a Kepler ellipse. The source must be stationary over the averaging interval, the quadrupole perturbation must be small there, and other accelerations must be separately modelled or removed.

The tensor is not an arbitrary unphysical label. For example, put positive mass on a thin sphere of radius $R_0$, with mass per solid angle

$$
\sigma(\boldsymbol n)=\frac{M}{4\pi}
[1+\epsilon\boldsymbol n^TA\boldsymbol n],
\quad A=A^T,\quad\operatorname{tr}A=0,
\quad |\epsilon|\|A\|_2<1.
\tag{2}
$$

The source has positive mass everywhere, total mass $M$ and zero dipole. The spherical fourth-moment identity gives

$$
Q=GR_0^2\int\sigma(\boldsymbol n)
\left(\boldsymbol n\boldsymbol n^T-\frac I3\right)d\Omega
=\frac{2GMR_0^2\epsilon}{15}A.
\tag{3}
$$

Thus all sufficiently small symmetric trace-free tensor directions can be realized by positive source deformations. A hydrostatic or material-equilibrium law for a particular star is an additional question; the exterior source-moment construction itself is explicit. Sixty-four independent shell cases were checked by separate Gauss/Fourier integration.

## 2.2 Average the native force before constructing its readout

Let $a,e,\boldsymbol\ell$ be the Kepler semimajor axis, eccentricity and unit angular-momentum direction. Define

$$
h=\sqrt{\mu a(1-e^2)},\qquad
C=\frac{3}{4a^3(1-e^2)^{3/2}}.
\tag{4}
$$

Using true anomaly $f$, $dt=r^2df/h$ and
$r=a(1-e^2)/(1+e\cos f)$, integration over a full orbit gives

$$
\left\langle\frac{\boldsymbol n\boldsymbol n^T}{r^3}\right\rangle
=\frac{I-\boldsymbol\ell\boldsymbol\ell^T}
{2a^3(1-e^2)^{3/2}}.
\tag{5}
$$

The terms odd in the in-plane direction vanish. Contracting with trace-free $Q$ gives

$$
\langle\Phi_Q\rangle=C\boldsymbol\ell^TQ\boldsymbol\ell.
\tag{6}
$$

The secular torque and intrinsic in-plane apsidal rate are

$$
\dot{\boldsymbol\ell}
=-\frac{2C}{h}\boldsymbol\ell\times Q\boldsymbol\ell,
\qquad
\dot\varpi_{\rm int}
=-\frac{3C}{h}\boldsymbol\ell^TQ\boldsymbol\ell.
\tag{7}
$$

The apsidal convention is the in-plane rotation of the eccentricity direction, equivalently $\dot\omega+\cos i\,\dot\Omega$ in nonsingular orbital coordinates. Exactly circular orbits have no defined eccentricity direction; the displayed apsidal expression has a formal circular limit, not a measurable periapsis on a perfect circle. Direct integration of torque and the eccentricity-vector derivative independently reproduces (7) in the code. Orbital precession as a multipole readout has established precedents, including the two-orbit Kerr testing programme. [P2]

Normalize the separated quadrupole readings:

$$
y_{\ell}:=\frac h{2C}\boldsymbol\ell\times\dot{\boldsymbol\ell}
=(I-\boldsymbol\ell\boldsymbol\ell^T)Q\boldsymbol\ell,
\qquad
s_{\ell}:=-\frac h{3C}\dot\varpi_{\rm int}
=\boldsymbol\ell^TQ\boldsymbol\ell.
\tag{8}
$$

Their joint value is especially simple:

$$
\boxed{y_{\ell}+s_{\ell}\boldsymbol\ell=Q\boldsymbol\ell.}
\tag{9}
$$

The plane turn carries two tangential quantities. The in-plane apsidal motion supplies the omitted longitudinal component. Both are consequences of one source, not independent adjustable fields.

# 3. Exactly which tensor distinctions remain hidden?

## 3.1 A null-space theorem for plane turns

**Proposition G07-1 — Plane-turn completeness.** Let $\boldsymbol\ell_1,\ldots,\boldsymbol\ell_N$ be a nonempty family of unit orbital normals. Join two normals in a graph whenever their inner product is nonzero. Let $c$ be the number of connected components, let $r$ be the dimension of their linear span, and put $s=3-r$. The null space of all the normalized plane-turn readings in (8), restricted to symmetric trace-free $Q$, has dimension

$$
\boxed{\dim\ker\mathcal D=c+\frac{s(s+1)}2-1.}
\tag{10}
$$

**Proof.** An invisible tensor satisfies $Q\boldsymbol\ell_i=\alpha_i\boldsymbol\ell_i$. Symmetry implies
$(\alpha_i-\alpha_j)\boldsymbol\ell_i\cdot\boldsymbol\ell_j=0$. Thus the eigenvalue is constant on each graph component, and $Q$ acts as a scalar on that component's span. Different component spans are orthogonal. Symmetry removes cross terms between the total sampled span and its orthogonal complement. On the $s$-dimensional unsampled complement, an arbitrary symmetric form remains. This gives $c+s(s+1)/2$ parameters before the single independent trace condition, proving (10). Every such block form is invisible, so the count is exact. $\square$

This theorem concerns exact normal directions. With uncertain or nearly orthogonal directions, the singular values of the actual noisy design replace a binary numerical decision about graph edges.

| Orbit-normal arrangement | Plane-turn information out of five |
|---|---:|
| One plane | 2 |
| Two distinct nonorthogonal normals | 4 |
| Two perpendicular normals | 3 |
| Three mutually perpendicular normals | 3 |
| Connected normals confined to a plane | 4 |
| Three spanning normals with connected nonorthogonality graph | 5 |

Three perpendicular orbital planes are therefore not a complete nodal experiment. A tensor $Q=\operatorname{diag}(q_1,q_2,-q_1-q_2)$ produces zero plane turn on all three coordinate normals. Its principal-axis shape is still present and its apsidal consequences need not vanish. These are physical small source deformations by (2), not failures invented outside the admitted tensor class.

## 3.2 Two full orbital readings suffice

**Proposition G07-2 — Two-plane recovery with apsidal information.** Two nonparallel normals and the full readings $Q\boldsymbol\ell_i$ determine an arbitrary symmetric trace-free $3\times3$ tensor uniquely. One full reading has rank three and is insufficient.

**Proof.** The difference between two compatible tensors annihilates the span of the two normals. Symmetry restricts that difference to their one-dimensional orthogonal complement. A symmetric form supported on one dimension has one eigenvalue, which the trace-free condition sets to zero. $\square$

For two nonorthogonal nodal normals, the one remaining kernel direction acts as a common scalar on their span. One apsidal scalar from either sampled orbit fixes it. For perpendicular nodal normals, two hidden diagonal directions remain, so one apsidal scalar does not suffice. The exact matrix ranks are checked independently.

These are minimality claims for the declared, already separated **secular** channels. Phase-resolved non-averaged motion can contain more information. The theorem is not a universal claim that every physical quadrupole experiment requires two stars.

# 4. A balanced readout with no weak quadrupole direction

## 4.1 Six orbital normals

Put $\varphi=(1+\sqrt5)/2$ and normalize the following six vectors:

$$
(0,1,\varphi),\ (0,1,-\varphi),\
(1,\varphi,0),\ (1,-\varphi,0),\
(\varphi,0,1),\ (\varphi,0,-1).
\tag{11}
$$

They represent six unoriented axes of an icosahedron. The sign of a measured angular-momentum normal still follows its motion convention; reversing it changes both sides of (8) consistently. The appearance of the golden ratio here is the geometry of this standard arrangement, not evidence that a stellar system is selected by the copy dynamics.

**Proposition G07-3 — Isotropic quadrupole recovery.** For these normals and every symmetric trace-free $Q$,

$$
\boxed{\sum_{i=1}^{6}\|y_i\|^2=\frac65\|Q\|_F^2,}
\tag{12}
$$

and

$$
\boxed{Q=\frac56\sum_{i=1}^{6}
\operatorname{sym}(y_i\boldsymbol\ell_i^T).}
\tag{13}
$$

**Proof.** Direct coordinate summation using $\varphi^2=\varphi+1$ gives

$$
\sum_i\ell_i\ell_i^T=2I,\qquad
\sum_i\ell_{ia}\ell_{ib}\ell_{ic}\ell_{id}
=\frac25(\delta_{ab}\delta_{cd}+\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}).
\tag{14}
$$

Hence $\sum_i\|Q\ell_i\|^2=2\|Q\|_F^2$ and
$\sum_i(\ell_i^TQ\ell_i)^2=4\|Q\|_F^2/5$. Subtraction proves (12). The adjoint of the tangent readout is the symmetric trace-free part of $y\ell^T$; the trace already vanishes because $y\cdot\ell=0$. Polarizing (12) gives $\mathcal D^*\mathcal D=6I/5$, proving (13). $\square$

The code verifies the matrix identity symbolically over the golden quadratic field and independently recovers 200 random tensors numerically.

## 4.2 What optimality means here

Use Frobenius-orthonormal tensor coordinates and suppose each normalized plane-turn measurement has the same isotropic variance $\sigma^2$ in its two-dimensional tangent plane. For any one normal the information matrix has trace one: in axes with $\ell=e_3$, the two visible tensor basis coordinates each enter with squared coefficient $1/2$. Thus $N$ planes have total information trace $N$.

The smallest eigenvalue of a five-dimensional information matrix cannot exceed its average $N/5$. For six planes, (12) attains this upper bound in every direction. It maximizes the weakest tensor sensitivity at this fixed measurement cost. The inverse has condition number one, coefficient covariance $(5/6)\sigma^2I$, and deterministic error bound

$$
\|\widehat Q-Q\|_F\leq\sqrt{5/6}\,\|\epsilon\|.
\tag{15}
$$

Six is not the minimum number of planes; three suitable nodal planes already give full rank. The balanced design trades redundancy for equal sensitivity. Real orbital semimajor axes, eccentricities, timing errors and nuisance correlations generally produce unequal noise after normalization. That experiment requires its actual covariance and available orbital geometry; (12) does not promise that six physical stars with the desired properties exist or can be controlled.

![Information eigenvalues per plane, with equal normalized tangent noise. The perpendicular experiment leaves two tensor directions hidden; the six-normal design distributes information equally. This is a calculated design comparison, not an observing forecast.](figures/plane_information.png){width=95%}

## 4.3 Relation to the negative S301 result

The recovered S301 replay returns an aligned spin benchmark $\sigma_\chi=0.1182421$, while the general 20 per cent quadrupole departure has calibrated closure power $0.0035$ against a Kerr false-positive rate $0.002833$. The dataset therefore does not acquire useful quadrupole sensitivity merely because the algebraic closure is exact. [S2]

This pass replayed the saved design matrices and truth trajectories, then regenerated the local linearized inference and repeated-noise statistics. It did not regenerate every trajectory derivative, integrate a new multi-star model, or perform nonlinear posterior sampling. That distinction is recorded in the execution ledger.

Equations (10)–(15) supply a structural part of the next design: which separated quadrupole directions another orbital plane can add. A complete S301-plus-other-stars calculation must still retain spin, finite orbital arcs, reference-frame terms, stellar perturbations, redshift and light-travel effects, both source branches and the instrument likelihood. Testing a Kerr quadrupole requires fitting the quadrupole independently first; inserting its spin relation into the fit would remove the question being tested.

# 5. The planet's orbit, radial response and vertical response

## 5.1 Continue the sphere-first planetary calculation

The existing Mars lesson recovers $\Gamma=\Omega^2(a/R_0)^3=\mu/R_0^3$ in a circular monopole model. It explicitly retains the body's radius as a relative ruler, the timed sweep and the orbital deprojection. Its more general elliptic expression uses semimajor axis and mean motion, not instantaneous radius and angular speed. No actual image-position fit was performed in that lesson. [S4]

The new question is what remains hidden when a source is not exactly spherical. Consider a stationary axisymmetric potential $\Phi(R,z)$ symmetric about $z=0$. A stable equatorial circular orbit has

$$
\Omega^2=\frac{\Phi_R}{R},\qquad
\omega_R^2=\Phi_{RR}+3\frac{\Phi_R}{R},\qquad
\omega_z^2=\Phi_{zz},
\tag{16}
$$

all evaluated at the guiding orbit. The radial and vertical frequencies are the small-oscillation responses to independently specified deviations from circular motion. The radial formula follows by differentiating $\Phi+h_z^2/(2R^2)$ while holding the conserved axial angular momentum fixed. Vertical reflection symmetry removes the mixed derivative there. Stability requires all relevant squared frequencies to be positive. These formulas and the identity below are classical, with explicit modern treatments in [P3, P4].

## 5.2 A common-field identity removes all exterior shape multipoles

Adding the last two quantities in (16) and subtracting twice the first gives

$$
\boxed{\omega_R^2+\omega_z^2-2\Omega^2
=\Phi_{RR}+\frac{\Phi_R}{R}+\Phi_{zz}=\nabla^2\Phi.}
\tag{17}
$$

In an empty Newtonian exterior this is zero, independently of the source's exterior harmonic multipoles. With local mass density and the stipulated weak-field cosmological term,

$$
\omega_R^2+\omega_z^2-2\Omega^2=4\pi G\rho-\Lambda c^2.
\tag{18}
$$

The identity is not a new gravitational law. It is an exact common-source consistency relation at the specified approximation order. Outside that class, relativistic, rotating-frame, non-axisymmetric, finite-amplitude and non-gravitational corrections must be included before a residual is interpreted as matter density or a cosmological constant. In particular this pass does not claim that Mars measurements determine $\Lambda$.

## 5.3 One-radius inverse in a declared three-coefficient family

Use

$$
\Phi=-\frac{\mu}{r}+\frac{q_2}{r^3}P_2(z/r)-\frac\lambda2r^2.
\tag{19}
$$

Here $q_2=\mu J_2R_0^2$ in the conventional axisymmetric normalization, and $\lambda=\Lambda c^2/3$ only under the stated cosmological identification. Put $X=\mu/R^3$ and $Y=q_2/R^5$. Then

$$
\begin{pmatrix}\Omega^2\\\omega_R^2\\\omega_z^2\end{pmatrix}
=\begin{pmatrix}1&3/2&-1\\1&-3/2&-4\\1&9/2&-1\end{pmatrix}
\begin{pmatrix}X\\Y\\\lambda\end{pmatrix}.
\tag{20}
$$

**Proposition G07-4 — Three-response inverse.** The inverse is

$$
\boxed{\lambda=\frac{2\Omega^2-\omega_R^2-\omega_z^2}{3},\quad
Y=\frac{\omega_z^2-\Omega^2}{3},\quad
X=\Omega^2-\frac32Y+\lambda.}
\tag{21}
$$

Substitution proves both directions. With a calibrated radius, recover $\mu=R^3X$ and $q_2=R^5Y$. With only $R/R_0$, recover the corresponding normalized parameters $\mu/R_0^3$ and $q_2/R_0^5$. Neither route splits $G$ from $M$ without independent information.

A circular path alone does not distinguish the three coefficients. At $R=3$, the pairs $(\mu,q_2)=(1,0.02)$ and $(0.983333\ldots,0.12)$ with $\lambda=0$ have the same $\Omega^2$. Their radial and vertical responses differ. Thus the additional probes act on the missing source distinction rather than refitting the circular trajectory.

![A continuous model family shares one guiding circle and orbital rate. Its radial and vertical restoring frequencies differ. Units are chosen model units, and no planet has been fitted.](figures/same_circle.png){width=95%}

## 5.4 A second radius exposes and repairs an omitted fourth multipole

Add $q_4P_4(z/r)/r^5$ to (19). Let $Z=q_4/R^7$. The three frequency corrections are respectively $-15Z/8$, $45Z/8$ and $-75Z/8$. They still cancel in (17). A zero Poisson residual therefore does not prove that the truncated monopole–quadrupole model is complete.

Applying the simpler inverse (21) at radius $R_i$ returns

$$
A_i:=\mu_{\rm apparent}(R_i)=\mu+\frac{15q_4}{8R_i^4},\qquad
B_i:=q_{2,\rm apparent}(R_i)=q_2-\frac{5q_4}{2R_i^2},
\tag{22}
$$

while recovering the same $\lambda$. For two distinct radii,

$$
\boxed{q_4=-\frac25\frac{B_1-B_2}{R_1^{-2}-R_2^{-2}},\quad
q_2=B_1+\frac{5q_4}{2R_1^2},\quad
\mu=A_1-\frac{15q_4}{8R_1^4}.}
\tag{23}
$$

The six measured combinations contain four model coefficients and must obey two residual conditions:

$$
\boxed{A_1-A_2+\frac34(R_1^{-2}+R_2^{-2})(B_1-B_2)=0,\qquad
\lambda_1-\lambda_2=0.}
\tag{24}
$$

These identities are obtained by elimination from one potential; the code proves the frequency expressions symbolically and verifies 100 independent parameter recoveries. More radii can test the recovered source without further fitting. Higher multipoles or other dynamics can defeat (24); agreement is a test of this family, not a unique identification among all gravitational fields.

![The fixed source has $\mu=1$, $q_2=0.05$, $q_4=0.08$ and $\lambda=0$. Ignoring the fourth multipole produces a radius-dependent apparent quadrupole. Two selected radii recover its omitted coefficient.](figures/source_consistency.png){width=95%}

# 6. Light must agree with dynamics, not merely with another light formula

The original Simplics calculation independently evaluates the leading delay and bending formulas from a supplied weak spherical source and eliminates the common $GM$. Its synthetic benchmark is preserved and rerun. [S3]

A useful extension is to retain the post-Newtonian parameter $\gamma$. For the same leading static PPN geometry [P8], with impact parameter $b$ and $\mathcal L=\ln(4r_1r_2/b^2)$,

$$
\Delta t=\frac{(1+\gamma)\mu}{c^3}\mathcal L,\qquad
\alpha=\frac{2(1+\gamma)\mu}{bc^2}.
\tag{25}
$$

Both light readings determine the same quantity,

$$
\frac{c^3\Delta t}{2\mathcal L}
=\frac{bc^2\alpha}{4}
=\frac{1+\gamma}{2}\mu.
\tag{26}
$$

Their agreement alone cannot separate $\gamma$ from $\mu$. For example $(\mu,\gamma)$ and $(4\mu/3,1/2)$ give the same readings when the first pair has $\gamma=1$. An independent orbital estimate $\mu_{\rm orbit}$ adds the missing comparison:

$$
\boxed{\gamma=\frac{c^3\Delta t}{\mathcal L\mu_{\rm orbit}}-1.}
\tag{27}
$$

The source, endpoint geometry, clock conventions and approximation order must match. A dynamical mass already fitted assuming the desired light law is not independent evidence. The point is a dependency statement: two channels can agree because they share the same unidentified product.

# 7. Cosmological inputs and a continuity test

## 7.1 Recovered values are inputs or outputs of specific branches

The archived CAMB tracker has explicit dictionaries. The baseline sets $H_0=67.36$ and the LiMB dictionary sets $H_0=67.4$. The code passes both through `set_cosmology`; neither value is a Hubble constant inferred by that script. The LiMB density and primordial expressions are also declared inputs to CAMB's standard evolution. This is distinct from the conditional $67.3617164$ returned by the separate gravitational coefficient calculation. [S1, S5]

The tracker defaults to $k=\pi/r_\star$ using each model's own sound horizon. That is an understandable model-relative selection, but two such runs generally follow different comoving wavelengths. A claim about the same Fourier mode requires one common supplied $k$.

The exact copied dictionaries are saved in `data/camb_input_dictionary.json`. They were captured by calling the original functions against a recording parameter object. This checks what is supplied, not CAMB's propagation.

## 7.2 The physical slip must use matched variables

The old diagnostic subtracts a photon variable from `v_newtonian_baryon`. CAMB's documented Newtonian baryon transfer velocity carries a factor $-k/\mathcal H$ and a frame transformation; it is not simply the baryon velocity in the covariant perturbation equations. Direct subtraction is not justified without matching definitions. The precise scaling of the old photon name is therefore not guessed. [P5, P6]

Use explicit CAMB symbolic variables instead: photon heat-flux variable $q_\gamma$ and baryon velocity $v_b$, in one declared frame. The pinned 1.6.6 equations give

$$
\delta_\gamma'=-k(4z/3+q_\gamma),\qquad
\delta_b'=-k(z+v_b),
\tag{28}
$$

where a prime is conformal-time derivative and $z$ is the common expansion perturbation variable, not redshift in this equation. Define

$$
E=\delta_\gamma-\frac43\delta_b,\qquad
S=\frac34q_\gamma-v_b.
\tag{29}
$$

Then subtraction, not a new field assumption, gives

$$
\boxed{E'=-\frac{4k}{3}S,\qquad
E(\eta_2)-E(\eta_1)+\frac{4k}{3}\int_{\eta_1}^{\eta_2}S\,d\eta=0.}
\tag{30}
$$

The common time-slicing density shift cancels from $E$. Under a velocity-frame change $q_\gamma\mapsto q_\gamma-4\Delta u/3$ and $v_b\mapsto v_b-\Delta u$, $S$ is unchanged. This is a standard linear photon–baryon continuity consequence. It supplies an internal test of a physically matched readout; it does not test a new Continuance cosmology by itself.

The new optional driver pins CAMB 1.6.6, requires a shared explicit $k$, and asks for the symbolic variables directly. It avoids numerically differentiating transfer functions by checking the integral form. The source is syntax-checked but not integrated in this runtime: CAMB was absent, and installation/download failed because network access was unavailable. `audit/camb_execution_attempt.log` preserves the explicit unavailable result. A 10,001-point synthetic identity check passed, but it is not a substitute for the unexecuted CAMB evolution.

## 7.3 Terminal probability is a joint-state assertion

The inherited root-record calculation obtains $r^{240}$ under its multiplicative local/monoidal rule. The exponent therefore carries a joint-composition assumption, not only the one-root marginal value. [S1]

As a deliberately changed ensemble, mix independent Bernoulli root records with weight $1-\epsilon$ and a shared all-roots Bernoulli record with weight $\epsilon$. Every root marginal remains $r$, but the all-contracted probability becomes

$$
P_{\rm all}=(1-\epsilon)r^{240}+\epsilon r.
\tag{31}
$$

At $\epsilon=r^{239}$ its ratio to the independent result is $2-r^{239}$. This is an explicit non-monoidal control, not a counterexample satisfying the original product premise and not a claim of measured correlations. It locates where a possible physical correction would enter: the joint source rule. It does not erase the golden algebra upstream.

# 8. Execution evidence and continuation record

The complete new suite passed **34 named methods in normal and optimized Python**. Repeating a method is not a second discovery. The evidence JSON records the actual environment, source hashes and numerical bounds. The following counts overlap where the same construction supports several checks.

| Verification block | Executed scope |
|---|---|
| Orbit average | Four eccentricities; independent time-weighted integrals |
| Secular torque and apsis | Three eccentricities; eccentricity-vector and force integration |
| Channel normalization | 100 independent tensors/orbit configurations |
| Plane completeness | All 127 nonempty subsets of seven exact-direction candidates |
| Balanced design | Exact symbolic information identity; 120 random design controls |
| Tensor recovery | 200 six-plane cases; 80 two-full-plane cases; 40 explicit-adjoint inverses |
| Noise and frame checks | 120 perturbations; 30 common rotations |
| Planetary inverse | 200 three-coefficient cases; 60 two-radius consistency cases |
| Fourth-multipole inverse | 100 parameter cases |
| Exterior-field cancellation | Symbolic harmonic degrees 0, 2, 4, 6 and 8 |
| Light/dynamics closure | Exact product-degeneracy and independent-parameter controls |
| Photon–baryon continuity | Symbolic frame/continuity identities; 10,001 synthetic points |
| Cosmological source inputs | Two original dictionaries; no transfer evolution |
| Positive source realization | 64 mass shells; 128 quadrature nodes per shell |

The largest six-plane tensor reconstruction residual is approximately $3.16\times10^{-15}$ in the chosen model units. The largest fourth-multipole recovery error is $3.18\times10^{-15}$. These are implementation residuals, not observational uncertainties or proof of an astronomical model.

The inherited commands are documented separately. Five gravity programs, two cache-backed S301 analyses and the original Simplics test returned exit code zero. S301's negative result is preserved. The archive checksums and immutable extracted sources allow a later reproduction to distinguish source custody, saved-input replay, fresh numerical integration and physical measurement.

The wider recovery queue remains explicit. This pass has not recovered or rerun the original Earth 4.44 mm calculation, the 1,673-point Chandler analysis, every planetary ephemeris comparison, Barnard/NMD7 measurement settings, or the original MGCAMB/hi_class steering chains. The newly recovered CAMB tracker is not a substitute for those historical runs. The programme can advance the source and readout proofs without falsely marking those datasets recovered.

The next mathematical pass remains Number Ocean, Collatz and cross-connections. The natural later observational work from this pass is a covariance-aware multi-orbit test with genuinely independent source channels, not another fit that assumes the relation it is supposed to test.

# Sources and attribution

**[S1]** Joseph Shields, *Gravitational Dynamics from Connected Relational Information*, final refined article, supplement, refinement note and reproducibility package, 24 August 2026. Library archive `file_00000000edf4820bb58be4a9196d3953`. Relevant locations: connected-to-direct conversion, nonlinear infrared conditions, microscopic/observer coefficient branch and supplied calibration. Original archive and extracted sources included.

**[S2]** Joseph Shields, *S301 End-to-End Observability Gate*, source v1, and *Physics Work Handoff — Sgr A*, S301, Observable Kerr Closure, and the Observability Gate*, v3, 22 August 2026. Archive `file_0000000072b0820b948900eafb4ab7bf`; handoff `file_0000000028f4820bb41831dc299a48a1`. The saved-design replay is a local inference calculation, not the proposed full nonlinear multi-star programme.

**[S3]** Joseph Shields, *Simplics: Light-Derived Relational Geometry Without a Primitive Metric*, 28 September 2026. Archive `file_0000000000708230a1531a8d72ae56d8`; §§4 and 6. Original flat-network and solar formula tests included and rerun.

**[S4]** Joseph Shields, *Continuance Illustrated Reader*, Edition 1.10, §A.5, PDF pages 34–37 (preserved printed pages 30–33). Library `file_00000000550c820baf4e78d46f6a5d00`. The normalized Mars response, projection/timing requirements and measurement limits are retained in an extracted text excerpt. The textbook is unchanged.

**[S5]** Joseph Shields, `continuance_camb_mode_tracker.py`, archived October source. Library `file_000000004040820b9b39d8bc888a3af0`. Original parameter dictionaries and diagnostic definitions are preserved unchanged; corrected optional driver is separately named.

**[P1]** S. Deser, “Gravity from self-interaction redux,” arXiv:0910.2975 (2009). Primary constructive account of nonlinear spin-two self-coupling. <https://arxiv.org/abs/0910.2975>

**[P2]** C. M. Will, “Testing the general relativistic ‘no-hair’ theorems using the galactic center black hole SgrA*,” *Astrophysical Journal Letters* **674**, L25 (2008), arXiv:0711.1677. Established orbital spin/quadrupole measurement programme; not the general five-component readout classification derived here. <https://arxiv.org/abs/0711.1677>

**[P3]** D. A. Bollimpalli, “Epicyclic frequencies of spheroidal stars with non-uniform density,” *MNRAS* **515**, 6164–6171 (2022), DOI 10.1093/mnras/stac2153, especially Eqs. (8), (15), (18) and (20). <https://academic.oup.com/mnras/article/515/4/6164/6657605>

**[P4]** T. Igata, “Extended mass and spheroidal deformation effects on epicyclic frequencies and periapsis shift in quasi-circular orbits,” *MNRAS* **540**, 2566–2577 (2025), DOI 10.1093/mnras/staf844. Primary treatment of the local-density epicyclic relation and approximation limits. <https://academic.oup.com/mnras/article/540/3/2566/8151487>

**[P5]** CAMB developers, *Matter power spectrum and matter transfer function variables*, official documentation; Newtonian velocity normalization. Consulted 10 October 2026. <https://camb.readthedocs.io/en/latest/transfer_variables.html>

**[P6]** CAMB developers, version 1.6.6, `fortran/equations.f90`; photon and baryon density equations and velocity-transfer assignments. Pinned implementation, inspected 10 October 2026. <https://raw.githubusercontent.com/cmbant/CAMB/1.6.6/fortran/equations.f90>

**[P7]** CAMB developers, *CAMB symbolic equations*, official source documentation; explicit $q_g$, $v_b$ and frame transformations. <https://camb.readthedocs.io/en/latest/_modules/camb/symbolic.html>

**[P8]** C. M. Will, “The Confrontation between General Relativity and Experiment,” *Living Reviews in Relativity* **17**, 4 (2014), §§4.1.1–4.1.2, arXiv:1403.7377. Author treatment of PPN light deflection and time delay. <https://arxiv.org/abs/1403.7377>

The source crosswalk and dependency ledger distinguish inherited inputs, reconstructed arguments, the new proofs, conditional physical realizations, and unavailable executions. This working report has not undergone external peer review or proof-assistant certification.
