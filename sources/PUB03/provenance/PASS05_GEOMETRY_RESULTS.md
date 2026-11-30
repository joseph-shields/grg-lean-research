# Continuance — Geometry Pass 05
## The shape, the carried turn, the clock and the complete history

**Joseph Shields · research developed with Astra · 10 October 2026**  
**Working version 0.1.** Source recovery, exact derivations and executable theoretical checks. The existing textbook and earlier papers are unchanged.

## Results of this pass

The previous geometry programme already established the progression from causal structure to a sampled metric, material deformation, tidal acceleration, physical calibration and complete cosmological history. This pass starts from those results rather than presenting them as new conjectures.

Three extensions are developed here.

**A distance history plus a carried initial turn recovers the tidal field.** For a smooth, nonsingular, three-dimensional geodesic probe cloud, its complete labelled distance history and three initial antisymmetric relative-motion values determine the connecting vectors and the observer's tidal matrix, up to a fixed orthogonal choice of axes. The three values are conserved. They need not be independently remeasured at every time. There is also a sharp lower bound for the tidal trace when those values are not supplied.

**The clock's remaining winding ambiguity has an exact sampling classification.** Rational between-step samples determine the integer winding label modulo the least common multiple of their denominators. A specified finite range of possible labels can be separated with a positive error margin. The continuous clock family itself is inherited, not newly selected here.

**A local expansion diagnostic carries the radiation branch classification.** In the stated radiation–positive-Lambda–positive-curvature FLRW model, three ideal proper-time quantities, H, Hdot and Hddot, recover the three local source/curvature combinations. Their discriminant tests whether the expanding solution supplies a full bang-to-unbounded-future history. In the enlarged dust+radiation model, the next derivative isolates precisely the omitted dust contribution.

These are working derivations using established Jacobi, Wronskian, sampling and Friedmann mathematics. No historical-priority claim is made. Their domains, proofs and counterexamples are stated below. No empirical dataset has been introduced.

## 1. Recovered sources and what was actually replayed

Three original archives were recovered and executed without changing their scientific code:

| Source | Fresh execution |
|---|---:|
| From Conformal Class to Physical Geometry v1.2 | 71 targeted checks passed |
| Reciprocal Radiation Consistency v1.4.1 | 34 scoped checks passed |
| Continuance Four-View Clock | 22 grouped checks passed |

These suites overlap. Their counts are not independent physical predictions or a proof-assistant certificate. The source archives remain byte-preserved in `original_archives/`. Their original result JSON files were copied to `audit/inherited_outputs/` before replay. Fresh outputs and captured console logs are separate. Some original scripts write a historical document date into their result file; that is not the time of this replay.

The 51-root geometry ledger remains a source-indexed derivation tree. Its local constructions are not erased by the later global radiation result. In particular, the parameter and reciprocal-factor calculation of Roots 44–47 survives at its actual scope; a label suggesting complete aeon histories must be read with the later v1.4.1 endpoint test. The general inhomogeneous conformal-factor and field-transfer problem is not silently declared solved by this pass.

## 2. Physical object and measurement contract

Take one freely falling reference observer and a small cloud of freely falling probes. In the infinitesimal geodesic-deviation limit, three independent connecting vectors are columns of an invertible real matrix X(t). Keep the probe labels fixed. Use one calibrated proper-time parameter and a parallel-propagated orthonormal rest frame along the reference geodesic.

Write

\[
\ddot X=-\mathcal T X,\qquad \mathcal T^T=\mathcal T. \tag{1}
\]

The matrix \(\mathcal T\) is the observer's symmetric tidal-acceleration operator. With t in seconds, it has units s^-2. With an orthonormal curvature tensor in inverse-square metres, \(\mathcal T=c^2(R^{\hat i}{}_{\hat0\hat j\hat0})\). It is not all twenty independent components of the four-dimensional Riemann tensor.

The distance record is the Gram matrix

\[
G=X^TX. \tag{2}
\]

Its entries are reconstructed from pairwise squared distances by polarization, with the reference observer included. For example,

\[
G_{ij}=\tfrac12\bigl(d_{0i}^2+d_{0j}^2-d_{ij}^2\bigr).
\]

An ideal distance movie supplies G(t), not an orientation relative to external axes. Unknown constant length normalization is permitted, provided it is shared by the entire movie and the initial-motion record. Unknown time-dependent normalization is not: it can manufacture or erase apparent expansion.

These are the native physical conditions already recorded in the earlier geometry manuscript [S1, Appendix B]. The standard geodesic-deviation/gravitational-compass framework supplies their physical interpretation [P2]. Finite probe separations require curvature-expansion corrections and an actual noise model. Non-gravitational acceleration must be excluded or explicitly modelled.

## 3. What the shapes omit is a conserved antisymmetric record

Define

\[
W=X^T\dot X-\dot X^TX,\qquad W^T=-W. \tag{3}
\]

This is a self-Wronskian with a stated sign convention. It records antisymmetric relative motion in material-label coordinates. It is not the primitive involution called Anti-Symmetry in Continuance, nor intrinsic particle spin. W has units length squared divided by time.

### Proposition G05-1 — Conservation of the missing relative-motion record

For (1), W is constant.

**Proof.** Differentiate (3). The two velocity-square terms cancel:

\[
\dot W=X^T\ddot X-\ddot X^TX
=-X^T\mathcal T X+X^T\mathcal T^TX=0. \tag{4}
\]

This is the classical Jacobi-Wronskian conservation, not a new conservation law [P1, Section 2, equation (2.6)]. Its role in the present construction is to replace an unknown orientation function by carried initial data.

In three dimensions W has three independent entries. They can be calculated from one directed initial-motion measurement, \((X_0,\dot X_0)\), in the stated nonrotating frame. The instantaneous angular-velocity tensor generally changes; W is the conserved material record, not a claim that a cloud rotates at a fixed angular speed.

## 4. Complete shape-and-turn reconstruction

### Theorem G05-2 — A shape movie and a constant W determine the Jacobi motion

Let G(t) be a smooth positive-definite d-by-d matrix on an interval, let W be a constant skew-symmetric matrix, and choose \(X_0\) with \(X_0^TX_0=G(t_0)\). Define

\[
A(t)=\tfrac12G^{-1}(\dot G+W). \tag{5}
\]

The linear matrix equation

\[
\boxed{\dot X=XA,\qquad X(t_0)=X_0} \tag{6}
\]

has a unique solution on that interval. It satisfies \(X^TX=G\), has the prescribed W, and determines a symmetric tidal operator \(\mathcal T=-\ddot X X^{-1}\).

All invertible Jacobi motions with that distance history arise this way. Choices of initial square root related by a constant orthogonal matrix give that same fixed change of spatial axes. Thus, after the distance history is supplied, the remaining relative-motion information consists of d(d-1)/2 initial real values, not an arbitrary additional function of time.

**Proof.** Let B=X^TX for the solution of (6). It obeys

\[
\dot B=A^TB+BA.
\]

The supplied G obeys the same equation, since

\[
GA=(\dot G+W)/2,\qquad A^TG=(\dot G-W)/2.
\]

The initial values agree, so uniqueness of this linear equation gives B=G. Hence X stays invertible and its antisymmetric record is \(GA-A^TG=W\). Differentiating that constant record shows \(X^T\ddot X\) is symmetric. Congruence then shows \(-\ddot X X^{-1}\) is symmetric. Conversely any Jacobi motion with G and W satisfies (5)–(6). If \(Y_0^TY_0=X_0^TX_0\), then \(Y_0=OX_0\) with O orthogonal; uniqueness gives Y=OX at all times. ∎

Continuity of A on compact subintervals supplies ordinary linear-ODE existence; positive definiteness keeps the reconstruction away from caustics. C^2 G suffices for the matrix result with continuous tidal operator; smooth G is used when discussing a smooth spacetime realization.

This is an inverse-data theorem for the declared geodesic cloud. It does not say that a distance movie predicts every future spacetime or that three numbers encode all gravitational degrees of freedom. Three initial values suffice for the general three-dimensional reconstruction; extra symmetry or a restricted tidal readout can need fewer. No universal lower bound on the number of physical instruments is claimed.

### Corollary G05-3 — Tidal eigenvalues without reconstructing the rotating axes

Define the symmetric material tidal form

\[
\boxed{
\mathcal B=\frac14(\dot G-W)G^{-1}(\dot G+W)-\frac12\ddot G.
} \tag{7}
\]

Then

\[
\mathcal B=X^T\mathcal T X. \tag{8}
\]

Consequently the generalized eigenvalues

\[
\det(\mathcal B-\lambda G)=0 \tag{9}
\]

are exactly the observer's tidal eigenvalues.

**Proof.** From \(X^T\dot X=(\dot G+W)/2\),

\[
\dot X^T\dot X=\tfrac14(\dot G-W)G^{-1}(\dot G+W).
\]

Differentiating G twice and using (1) gives

\[
\ddot G=2\dot X^T\dot X-2X^T\mathcal T X.
\]

This proves (7)–(8). Equation (9) follows by congruence with X. ∎

A constant change of material basis S sends all of G, W and \(\mathcal B\) to \(S^T(\cdot)S\). A constant change of ruler by c sends them to c^2 times themselves. Neither changes (9). A change of proper-time unit multiplies the tidal rates by the inverse square of that unit change.

## 5. Distance-only data still give an exact lower bound

Let \(\mathcal B_0\) be (7) with W=0. Cyclicity of the trace cancels the cross terms and gives

\[
\boxed{
\operatorname{tr}\mathcal T
-\operatorname{tr}(G^{-1}\mathcal B_0)
=\frac14\left\|G^{-1/2}WG^{-1/2}\right\|_F^2\geq0.
} \tag{10}
\]

**Proof.** The difference is \(-\tfrac14\operatorname{tr}(G^{-1}WG^{-1}W)\). The matrix \(G^{-1/2}WG^{-1/2}\) is skew-symmetric, so minus the trace of its square is its squared Frobenius norm. ∎

The zero-turn reconstruction is therefore the minimum tidal trace among the Jacobi motions compatible with a fixed distance history. Equality holds exactly when W=0. This is a trace bound, not a positive-semidefinite ordering of every possible tidal matrix. It is the retained-rotation contribution familiar from Raychaudhuri's relation, expressed directly in the measured shape variables [S1; P1].

This is a useful partial answer even before W has been measured: the missing information has a constrained physical effect, rather than an arbitrary correction.

## 6. A spherical cloud can conceal tidal focusing

Take

\[
s(t)=1+\alpha t>0,\qquad
\theta(t)=\frac{\omega t}{1+\alpha t},
\]

and let \(R_z(\theta)\) be rotation about a fixed axis. Set

\[
X(t)=s(t)R_z(\theta(t)). \tag{11}
\]

Every value of \(\omega\) gives the same distance history

\[
G(t)=s(t)^2I.
\]

The cloud remains spherical and has the same isotropic expansion. Nevertheless,

\[
W=2\begin{pmatrix}0&-\omega&0\\\omega&0&0\\0&0&0\end{pmatrix},
\qquad
\boxed{\mathcal T(t)=\frac{\operatorname{diag}(\omega^2,\omega^2,0)}{s(t)^4}.} \tag{12}
\]

Direct differentiation verifies \(\ddot X=-\mathcal T X\). At \(\omega=0\), the cloud is a flat-spacetime ballistic expansion. With nonzero \(\omega\), its rotation and the nonzero tidal focusing coexist while every pairwise distance is unchanged relative to the first case. The turn slows as \(\dot\theta=\omega/s^2\); it has not been kept constant by an unmodelled torque.

This is not the false curvature obtained by differentiating a rotating camera. Equation (1) is evaluated in a parallel frame. A local Lorentzian realization, with c=1, is

\[
ds^2=-[1+\mathbf x^T\mathcal T(t)\mathbf x]dt^2+d\mathbf x^Td\mathbf x. \tag{13}
\]

The central worldline \(\mathbf x=0\) is geodesic with proper time t. Its spatial coordinate axes are parallel there, and \(R^i{}_{0j0}=\mathcal T^i{}_j\) on that line. This establishes a local geometric realization of the example, not a specified global Einstein–matter solution. A chosen matter theory and its field equations would add their own conditions.

The first supplied figure uses \(\alpha=0.2\) and \(\omega=0,0.2,0.5\), in declared model time units. It plots the tidal trace while the distance record is identical in all three cases.

## 7. Reconstruction errors and caustics

Differentiating noisy distances is a real experimental burden. The formulas identify rather than remove it.

With G, Gdot and Gddot fixed, perturb W by a skew matrix E with \(\|E\|_2\leq\epsilon\). The ordered tidal eigenvalues change by at most

\[
\frac{\|G^{-1}\|_2^2}{4}
\left[2(\|\dot G\|_2+\|W\|_2)\epsilon+\epsilon^2\right]. \tag{14}
\]

This follows by expanding (7), applying submultiplicativity and conjugating by \(G^{-1/2}\), then using the symmetric eigenvalue perturbation bound. If only Gddot has error E, the bound is

\[
\tfrac12\|G^{-1}\|_2\|E\|_2. \tag{15}
\]

These are individual error bounds, not a complete instrument covariance budget. Uncertainty in G itself needs its own inverse-matrix and conditioning bound.

As the smallest eigenvalue of G approaches zero, reconstruction becomes ill-conditioned. That can be a caustic without any curvature singularity: \(X=\operatorname{diag}(1-t,1,1)\) has \(\mathcal T=0\) but loses rank at t=1. One must carry the full Jacobi state or re-anchor an independent probe family, not infer that spacetime lost a dimension.

## 8. From recurrent endpoints to a resolved clock branch

The inherited Four-View Clock classifies a restricted population-preserving, phase-covariant homogeneous semigroup with endpoint multiplier \(-\varphi^{-2}\). Its possible complex readings are

\[
w_j(s)=w_0e^{-\gamma s}e^{i(2j+1)\pi s},
\qquad \gamma=2\ln\varphi,\quad j\in\mathbb Z. \tag{16}
\]

The source already proves that integer samples do not determine j and that choosing the least positive winding is an additional selection. We ask instead what extra reading distinguishes the branches.

### Proposition G05-4 — Exact rational sampling classification

At rational progress values \(s_\ell=a_\ell/b_\ell\) in lowest terms, two branches j and k with the same nonzero calibrated initial reading agree at every sample exactly when

\[
\boxed{j-k\in B\mathbb Z,\qquad B=\operatorname{lcm}(b_1,\ldots,b_m).} \tag{17}
\]

**Proof.** Their ratio is \(e^{2\pi i(j-k)s}\). At a rational sample it is one exactly when \(b_\ell\mid(j-k)\). All divisibilities together give (17). ∎

Half-step readings determine parity; half- and third-step readings determine j modulo six. No finite rational sampling schedule uniquely selects an unbounded integer j.

If j is independently bounded to B consecutive integers with B at least two, one sample at s=1/B separates every candidate. The minimum complex-signal separation is

\[
\boxed{\delta_B=2|w_0|e^{-\gamma/B}\sin(\pi/B).} \tag{18}
\]

This is the nearest-neighbour chord of the B equally spaced candidate phases. With an independently known w0 and absolute complex-readout error less than \(\delta_B/2\), nearest-candidate decoding is unique. The numerical example uses B=17, w0=0.6, separation about 0.208363, and 272 error-direction examples inside a radius 0.083345.

An exactly known irrational sample separates all integer branches, but it has no positive uniform separation margin over an unbounded set. Infinitely many points on a circle cannot have a common positive pairwise separation. Exact identifiability must not be advertised as uniform noisy recoverability.

The progress parameter s and the semigroup family remain specified. Finite samples do not prove homogeneous physical time: the source's monotone warp \(h(s)=s+0.1\sin(2\pi s)\) retains every integer endpoint but fails additivity. No SI time scale or universal microscopic clock is inferred here. The quantum implementation itself belongs to the source and the upcoming quantum pass.

## 9. A local readout of the global radiation branch condition

The frozen radiation paper uses c=1, positive \(m,\Lambda,k\), radiation throughout the tested history, and

\[
(a')^2=\frac m3-ka^2+\frac\Lambda3a^4,\qquad H=\dot a/a. \tag{19}
\]

A prime is a conformal-time derivative; dots in the following formulas are cosmic proper-time derivatives. Define local quantities with dimensions of rate squared:

\[
L=\Lambda/3,\qquad R=\frac{m}{3a^4},\qquad C=\frac{k}{a^2}.
\]

Here R denotes the radiation contribution, not scalar curvature, and C is the spatial-curvature contribution. Then

\[
H^2=L+R-C,\qquad \dot H=-2R+C,\qquad
\ddot H=8HR-2HC. \tag{20}
\]

### Theorem G05-5 — Exact local reconstruction and branch discriminant

At any H nonzero,

\[
\boxed{
R=\frac12\dot H+\frac{\ddot H}{4H},\quad
C=2\dot H+\frac{\ddot H}{2H},\quad
L=H^2+\frac32\dot H+\frac{\ddot H}{4H}.
} \tag{21}
\]

Moreover,

\[
\boxed{
\mathscr D=H\ddot H-\dot H^2+2H^2\dot H
=4LR-C^2
=\frac{4m\Lambda/9-k^2}{a^4}.
} \tag{22}
\]

**Proof.** Equations (20) are three linear relations in the local combinations L,R,C after division of the third by nonzero H. Solving gives (21); substitution and expansion give (22). Radiation and curvature conservation give \(\dot R=-4HR\), \(\dot C=-2HC\), and hence

\[
\boxed{\dot{\mathscr D}=-4H\mathscr D.} \tag{23}
\]

Thus the sign cannot change along a positive-radius solution of this model. ∎

For the expanding branch, \(\mathscr D>0\) is exactly the already-proved strict endpoint condition \(m\Lambda>9k^2/4\). It means that the solution through the admitted state has a bang in its finite proper-time past and an unbounded future with finite remaining conformal duration. At equality, the lower critical branch lacks future infinity and the upper critical branch lacks a bang. The ratio \(2L/C=a^2/a_E^2\) distinguishes those two sides. Below equality, a forbidden radius interval separates the recollapsing bang branch from the bouncing, large-radius branch.

This is a local diagnostic of a globally specified homogeneous model, not a theorem that arbitrary local measurements determine global topology or all future physics. The global conclusion comes from the known Friedmann evolution and its proved endpoints [S2; P3–P5].

### Exactly what the extra derivative earns

Three examples have H=1 and Hdot=1 at the comparison event:

| R | L | C | Hddot | D | 4LR/C² |
|---:|---:|---:|---:|---:|---:|
| 1/8 | 17/8 | 5/4 | -3/2 | -1/2 | 17/25 |
| 1/4 | 9/4 | 3/2 | -1 | 0 | 1 |
| 1/2 | 5/2 | 2 | 0 | 1 | 5/4 |

They share the first two expansion readings but fall into three different branch classes. This is a direct obstruction to classifying that unrestricted local task from H and Hdot alone. The second supplied figure integrates their complete homogeneous histories; its curves are not observations.

At a nonstatic turning point H=0, use Hdot nonzero and the next derivative instead:

\[
L=\frac{H^{(3)}}{4\dot H}+\frac32\dot H,\qquad
R=L-\dot H,\qquad C=2L-\dot H. \tag{24}
\]

The static case needs separate data. Finite uncertainty must also be retained: the supplied exact interval calculation gives a sign-definite result for the separated examples but correctly leaves a small neighbourhood of the critical example unresolved. A near-zero decimal residual is not a proof of exact criticality.

## 10. The added dust term is recoverable from the next rate of change

The existing CCC paper correctly says that adding dust changes both the reciprocal matter powers and the trace equation. This pass does not transport positive dust through a crossover. It solves a smaller additional problem: what local expansion information identifies the dust term in the enlarged known model?

Let M be the positive dust contribution to H². Then

\[
H^2=L+R+M-C,\quad
\dot H=-2R-\tfrac32M+C,
\]

with \(\dot M=-3HM\). Continue to define \(\mathscr D\) by the left side of (22). Direct differentiation gives

\[
\boxed{\dot{\mathscr D}+4H\mathscr D=\tfrac32H^3M.} \tag{25}
\]

Therefore, at H nonzero,

\[
\boxed{M=\frac{2}{3H^3}(\dot{\mathscr D}+4H\mathscr D).} \tag{26}
\]

Since Ddot uses H through its third derivative, this is one additional ideal proper-time reading. The corrected inverse is

\[
R=\tfrac12\dot H+\frac{\ddot H}{4H}-\frac38M,
\]
\[
C=2\dot H+\frac{\ddot H}{2H}+\frac34M,
\qquad
L=H^2+\tfrac32\dot H+\frac{\ddot H}{4H}+\frac18M. \tag{27}
\]

The source model now contains four independently retained combinations. In logarithmic expansion N=ln(a/a0), its H² signal has powers 0,2,3,4:

\[
H^2(N)=L-C_0e^{-2N}+M_0e^{-3N}+R_0e^{-4N}.
\]

Its first four N-derivative values are a Vandermonde transform of these four contributions, with determinant 48. The first three rows have rank three. This proves the exact count for this linear coefficient-recovery task.

Equation (26) is not a model-independent dust detector. Additional fluids, interaction between components, a varying Lambda, modified gravity or time-calibration drift can change its interpretation. Within the specified enlarged family, however, the failed radiation-only consistency relation does not give an arbitrary discrepancy: it identifies the missing term exactly.

## 11. The CCC matching result is retained at its full strength

The existing reciprocal coefficient map is

\[
a_+=b/a_-,\qquad m_+=b^2\Lambda_-,\qquad \Lambda_+=m_-/b^2. \tag{28}
\]

Equal bridge/old physical scalar curvature gives \(b=3k/(2\Lambda_-)\). Preserving the positive physical Lambda then forces

\[
m\Lambda=9k^2/4.
\]

The new local discriminant is exactly zero there. The critical histories in the existing paper show why this algebraically closed choice does not provide a full bang-to-future-infinity aeon. The upper history reaches the local crossover and maps to the lower history, but the new lower history never reaches another future-infinity endpoint.

Tod's alternative \(b^2=m/\Lambda\) preserves both physical constants for arbitrary positive m and Lambda. A supercritical branch is then allowed, while the bridge/physical curvature ratio is \(1/\sqrt{\rho}\), where \(\rho=4m\Lambda/(9k^2)>1\). The obstruction is removed by changing a declared bridge prescription, not by changing the algebra or ignoring the endpoint.

The global obstruction, critical signed exchange, and alternative are inherited and freshly replayed [S2]. They are not newly claimed discoveries in Pass05. The local-derivative readout is the added interface to that result.

## 12. What must remain separate in the geometry programme

**Causal directions and physical metric scale.** Positive conformal rescaling retains null directions but generally changes calibrated intervals. The source's nine chosen tangent null constraints plus one timelike normalization are checked directly here. This is a tangent-space statement, not finite recovery of an arbitrary metric field.

**Local integrability and global scale transport.** In the source's fixed Weyl setting, \(\nabla\bar g=-2\beta\otimes\bar g\) is metric for \(e^{2\sigma}\bar g\) when \(\beta=d\sigma\). A closed beta on a non-simply-connected domain can retain a nonzero loop period. The test \(\beta=b\,d\theta\) on a circle carries period \(2\pi b\). That is a failure of a particular global metric gauge, not a proof that the region admits no metric.

**One cloud's tidal field and complete curvature.** The reconstruction supplies the symmetric operator along one observer. A full curvature compass requires the additional independent probe velocities and comparisons already discussed in the source [P2].

**Repeated phase and elapsed proper time.** Resolving the integer winding index in a known clock model is not the construction of a physical second or a clock transported through an aeon boundary.

**Local metric closure and complete evolution.** A finite local reconstruction does not supply all constraint-satisfying Cauchy data or a generic next-aeon matching law. The radiation classification is decisive because that smaller model's full equations and endpoint conditions have been explicitly supplied.

These distinctions are retained parts of the construction, not reasons to stop discussing physical mechanisms. Each tells us exactly which information a particular explanation is using and which next readout could discriminate it.

## 13. Fresh verification and deliverables

The new suite passes **32 named methods**, each executed in normal and optimized Python. Repeated execution is not counted as a different method. Explicit exception-based checks remain active under optimization.

Selected scopes:

- 108 exact Jacobi states across dimensions 2, 3 and 4; 48 exact constructive Gram identities.
- 120 random coordinate and tidal-spectrum comparisons, plus 120 trace-bound checks.
- 513 sample times in a forward Jacobi integration followed by first-order inverse reconstruction.
- 100 W-error cases and 100 second-distance-derivative error cases.
- 41 rational sampling schedules and 39,401 exact branch-pair alias tests.
- 272 bounded-error winding recoveries among 17 candidates.
- 240 radiation local-state recoveries, 120 dust+radiation mixtures, exact branch identities and six forward/backward history integrations.
- Exact caustic, rotating-frame, drifting-ruler, null-cone, scale-holonomy and zero-coherence controls.

The 3D Jacobi example has maximum connecting-matrix reconstruction error about 6.67e-16 and maximum tidal-entry discrepancy about 1.39e-16 against its generated reference trajectory. The independent radiation history integrations have maximum squared-scale discrepancy about 2.24e-12. These are numerical agreement measures within the chosen examples, not uncertainties on a physical model.

`src/geometry_recovery.py` implements the reusable interfaces. `src/verify_pass05.py` produces the data and audit report. `src/make_figures.py` recreates the two figures. The exact source IDs, file hashes, source lineage, dependencies and result records accompany them.

## 14. What the programme now has

**The initial turn is no longer an unspecified missing history: it is a conserved finite record that completes a concrete geometry-recovery problem.** Without it, the same distance movie admits a classified family of tidal explanations, and even that partial data gives a sharp trace bound.

**The clock's ambiguity is no longer merely “more timing information is needed”: the exact sampling schedule and separation margin are calculable.**

**The radiation endpoint test is no longer only a parameter inequality: it has an exact local expansion readout.** When one extra known matter component is admitted, one additional derivative restores coefficient recovery.

Pass06 can now continue into quantum, atomic mechanics and physical realization without repeating these geometric and clock derivations. The source-census and the eventual whole-programme evidence audit remain on the completion board.

## References and source roles

**S1.** Joseph Shields, *From Conformal Class to Physical Geometry*, v1.2, especially local reconstruction Appendix B, sections on Jacobi–Riccati dynamics, scale calibration, and the whole-history radiation test. Original source and 71-check suite preserved in the package.

**S2.** Joseph Shields, *A Global Consistency Test for Reciprocal Radiation Cosmologies*, v1.4.1, 5 October 2026. Full hypotheses, critical branches, Tod alternative, signed continuation and dust powers; original 34-check suite preserved.

**S3.** Joseph Shields, *Continuance: The Four-View Retained-Depth Clock*, 5 October 2026, sections 5–9. Supplies the classified winding family and its physical type; original 22-check suite preserved.

**S4.** Joseph Shields, *Canonical Root-Closure Ledger: CCC Physical Geometry*, v0.3. Earlier 51-root source tree, with later endpoint restrictions linked rather than silently overwritten.

**P1.** J.-H. Eschenburg and J. J. O'Sullivan, “Jacobi tensors and Ricci curvature,” *Mathematische Annalen* 252, 1–26 (1980), Section 2, especially equations (2.1), (2.2), (2.6). DOI: 10.1007/BF01420210. Primary source for the Jacobi/Wronskian machinery; it does not claim the particular inverse shape-and-turn protocol of this pass.

**P2.** D. Puetzfeld and Y. N. Obukhov, “Generalized deviation equation and determination of the curvature in General Relativity,” *Physical Review D* 93, 044073 (2016). DOI: 10.1103/PhysRevD.93.044073; arXiv:1511.08465. Primary source for operational curvature measurement using test bodies.

**P3.** P. Tod, “The equations of Conformal Cyclic Cosmology,” *General Relativity and Gravitation* 47, 17 (2015); arXiv:1309.7248. Alternative normalization and distinction between future and new-bang data.

**P4.** H. Friedrich, “Cosmologies with positive Lambda: hierarchies of future behaviour,” *Philosophical Transactions A* 382, 20230044 (2024); arXiv:2306.01564. Radiation branch and conformal-future analysis inherited by S2.

**P5.** O. Markwell and C. Stevens, “Toward fixing a framework for conformal cyclic cosmology,” *General Relativity and Gravitation* 55, 93 (2023). DOI: 10.1007/s10714-023-03142-3. Source of the particular matching prescription compared in S2; its normalization and adjacent textual error remain documented in the original source notes.

Public references were checked online during this pass. They are attributed as antecedents, not used to turn a theoretical example into a measured result. Third-party papers are referenced, not redistributed in this working package.
