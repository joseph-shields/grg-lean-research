# Continuance — Fields Pass 04
## Separating the field modes by retaining the relation between sources

**Joseph Shields · research developed with Astra · 10 October 2026**  
**Working version 0.1.** This is a source-recovery, reproduction and derivation pass. The textbook and earlier packages remain unchanged. The source interaction is the specified E8-indexed Abelian gauge network, not a claim that the copy matrix by itself derives this field content.

## What this pass closes

The complete original packages for the sourced network, its stability analysis, and its later source-selection analysis have been recovered. All three original verification suites have been executed again, without changing their source code: **125, 78 and 100 source-defined groups**, respectively. These counts overlap in mathematical content and are not 303 independent results. The two stored nonrelativistic ground-state enclosures were independently re-evaluated at 80 decimal digits by the original enclosure-recheck program.

A new calculation then continues the already established joint-source argument:

> **Two positive source-pair preparations can have exactly the same individual source marginals while their response difference selects only one specified massive field mode.**

The construction works with the existing finite pinned-source model. It also survives unknown fixed compact spherical source profiles outside their supports. A second equivalent formulation uses five root-relation preparations and an exact finite transform to recover the common response and all four screened responses. Four nearly coincident exponential rates no longer have to be extracted from one undifferentiated curve.

This changes the proposed measurement task, not the gauge action. It requires the stated control of relative internal source labels, a fixed calibrated source family, and a linear response readout. It does not claim that such source control is presently available for electrons, nuclei or laboratory matter.

The fresh independent suite has **24 named test methods**, passed in normal and optimized Python. No laboratory dataset was fitted.

---

## 1. The retained source chain

The three recovered historical stages should remain linked, not collapsed into the earliest warning.

**S1: From Internal Agreement to a Sourced Long-Range Field, Forward Derivation Pass 03, 20 September.** The action fixes the graph-coupled vector response and its source currents. Connectivity gives one common vector and a massive relative complement. Link variables supply 6,481 additional cycle coordinates, whose local triangle interaction was explicitly retained and certified. The diagonal-kinetic, root-local point-source example exposed a short-distance binding problem.

**S2: Stability and Low-Energy Signatures of an E8-Indexed Abelian Gauge Theory, 20 September.** This treats the positive kinetic family Z=I+eta L rather than ignoring the allowed kinetic term. It gives a sharp semirelativistic point-source comparison, full-operator nonrelativistic energy enclosures, a fixed-stiffness contact invariant, and an exact three-coefficient relation. Force, phase and bound-state shifts follow from the same response.

**S3: Source Selection and Range Tests in an E8-Indexed Gauge Theory, 20 September.** This supplies a matter hopping model, homogeneous and defect-localized sources, the distinction between one-source marginals and pair correlations, the finite-size confounding calculation, exterior range identities, and the conditioning of a four-mode range fit.

S3 was not in the original Pass 01 materialized set. Its original package is included here, along with S1 and S2. Later gravity/vacuum and integrated manuscripts were located; they are queued for the geometry, atomic and gravity passes, not silently claimed as reviewed by this pass.

The native graph-gauge mechanisms have established antecedents in Kan and Shiraishi [P1]. The semirelativistic spectral comparison uses the Coulomb/Yukawa framework discussed by Lucha and Schöberl [P2]. The finite E8 calculations, their source preparation and the new correlation-controlled readout must each be judged at their own stated scope.

## 2. One fixed interaction, not one new operator per observable

Use N=240 internal labels and the real graph Laplacian L. Its distinct levels and multiplicities are

\[
\lambda=(0,28,48,58,60),\qquad d=(1,8,35,112,84).
\tag{1}
\]

The projectors P_lambda are real symmetric, mutually orthogonal and complete:

\[
P_\lambda P_\rho=\delta_{\lambda\rho}P_\lambda,
\quad \sum_\lambda P_\lambda=I,
\quad P_0=\frac{\mathbf1\mathbf1^T}{N}.
\tag{2}
\]

A root label is an internal source/field label, not another coordinate of ordinary space. The adopted flat-spacetime gauge model has local algebra u(1)^240, not the E8 Lie algebra. For the conserved-current static sector,

\[
[-Z\nabla^2+\mu^2L]\Phi=g\rho,
\qquad Z=I+\eta L,\quad \mu>0,\ \eta\ge0.
\tag{3}
\]

With the solution decaying at spatial infinity, the dimensionless radial kernel is

\[
K(R)=P_0+\sum_{\lambda>0}f_\lambda(R)P_\lambda,
\qquad
f_\lambda(R)=\frac{e^{-\kappa_\lambda R}}{1+\eta\lambda},
\quad
\kappa_\lambda^2=\frac{\mu^2\lambda}{1+\eta\lambda}.
\tag{4}
\]

For vertex preparations i,j, the potential is

\[
V_{ij}(R)=\frac{\mathcal C}{R}\,N K_{ij}(R),
\qquad \mathcal C=Q_1Q_2\alpha\hbar c.
\tag{5}
\]

Here C is an overall physical charge/energy-length normalization, not a fitted graph coefficient. All radii in the new numerical example are in one model length unit; mu is its inverse. The example does not assign a physical laboratory length to that unit.

## 3. The stability warning was followed by a completed calculation

For the root-local equal-label point-source response, the short-distance coupling is

\[
\alpha_{\rm UV}=\alpha\left(1+\sum_{\lambda>0}\frac{d_\lambda}{1+\eta\lambda}\right).
\tag{6}
\]

For two finite positive masses in the stated spinless, instantaneous square-root Hamiltonian, the strict semibounded domain is alpha_UV<4/pi. Above 4/pi the uncut point-source form is unbounded below. With a prescribed fixed external source, the corresponding one-body threshold is 2/pi. These are different effective spectral problems. The endpoint equality is not needed in the strict domains used here. S2 gives the proof by the sharp Coulomb form inequality and by the bounded difference between the screened potential and its singular Coulomb part; [P2] supplies the classical spectral context.

Holding the source paper's CODATA-2022 central calibration alpha=0.0072973525643 fixed, the rerun gives:

| Comparison problem | Strict admissible eta |
|---|---:|
| Two finite masses | eta > 0.006744149824877621 |
| One particle, fixed external source | eta > 0.031862249902477206 |

The example eta=1/20 has alpha_UV=0.4695510674895962, below both thresholds. These are reproduced calculations for the stated calibration, not a fresh determination of alpha or an observed parameter exclusion.

The nonrelativistic ground-state calculation is separate. For eta=1/20, the original full-operator interval recheck reproduces

| Dimensionless inverse range chi | Lower energy / E_H | Upper energy / E_H |
|---|---:|---:|
| 100 | -0.502098427119 | -0.502098421783 |
| 1000 | -0.500017663747 | -0.500017661435 |

The supplied trial states and full differential residual, not merely finite-matrix eigenvalues, give these enclosures. They rule out a hidden much deeper ground state of those specific nonrelativistic operators. They do not establish all-order quantum-vacuum stability or identify measured hydrogen levels.

## 4. What the earlier source work already says about a relation

Let each source have a uniformly distributed internal label. There are still different joint preparations.

For an independent pair, the joint probability is 1/N^2. For a pair sharing one uniformly chosen label, it is delta_ij/N. Both one-source marginals are identical. Yet the screened mean response vanishes in the first preparation and contains all four multiplicity weights in the second. This exact distinction is already in S3, section “Pair correlations cannot be inferred from marginal charges.”

The next question is therefore specific: instead of keeping either no pair correlation or the entire matched-label correlation, can one retain a positive pair relation that selects exactly one mode?

## 5. New proposition F04-N1 — Positive balanced source-pair selection

Let P_l be a nonzero spectral projector of rank d_l with P_l 1=0 and constant diagonal d_l/N. Define two joint distributions

\[
\boxed{
\Pi^{(l,\pm)}_{ij}
=\frac1{N^2}\pm\frac{(P_l)_{ij}}{Nd_l}.
}
\tag{7}
\]

Both are nonnegative, normalized, and have uniform one-source marginals. For the mean response in (5),

\[
\boxed{
\mathbb E_{\Pi^{(l,\pm)}}[N K_{ij}(R)]=1\pm f_l(R).
}
\tag{8}
\]

Thus

\[
\boxed{
\frac{R}{2\mathcal C}
\left(\overline V_{l,+}(R)-\overline V_{l,-}(R)\right)=f_l(R).
}
\tag{9}
\]

**Proof of positivity.** Since P_l is a positive semidefinite projector,

\[
|(P_l)_{ij}|\le\sqrt{(P_l)_{ii}(P_l)_{jj}}=d_l/N.
\]

This makes both expressions (7) nonnegative. P_l 1=0 gives row and column sums 1/N and total mass one.

**Proof of selection.** The uniform term gives N times the uniform matrix average of K, namely one, because K1=1. The other term gives

\[
\pm d_l^{-1}\operatorname{Tr}(P_lK)=\pm f_l.
\]

Orthogonality removes every other nonzero mode. Nothing has been deleted from the underlying field; only the declared pair-averaged readout has changed. QED.

Within the symmetric family 1/N^2 +/- epsilon P_l/N, the coefficient epsilon=1/d_l is maximal: a same-label entry would become negative if epsilon exceeded 1/d_l. This maximality concerns that symmetric family, not all possible source protocols.

The plus/minus notation does not mean negative probabilities or reversed electrical charge. It labels two ordinary positive probability distributions. The two-source experiment is repeated in separate trials, not realized by introducing a many-source bath with unaccounted cross-interactions.

## 6. Only five relative-root preparations are needed

For this graph the possible inner products between two root labels are

\[
s=(2,1,0,-1,-2),\qquad n_s=(1,56,126,56,1).
\tag{10}
\]

n_s is the number of j labels in each relation to one fixed i. Let c_lambda(s)=N(P_lambda)_ij. The exact table is

| lambda / relation s | 2 | 1 | 0 | -1 | -2 |
|---|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 1 |
| 28 | 8 | 4 | 0 | -4 | -8 |
| 48 | 35 | 5 | -5 | 5 | 35 |
| 58 | 112 | -4 | 0 | 4 | -112 |
| 60 | 84 | -6 | 4 | -6 | 84 |

The table is inherited from S1 and freshly checked against projectors reconstructed from all 240 integer-coordinate roots. The probability of relation s in (7) is

\[
p^{(l,\pm)}_s=\frac{n_s}{N}\left(1\pm\frac{c_l(s)}{d_l}\right).
\tag{11}
\]

For instance, the two preparations isolating level 28 have relation probabilities

\[
(1/120,\ 7/20,\ 21/40,\ 7/60,\ 0),
\qquad
(0,\ 7/60,\ 21/40,\ 7/20,\ 1/120).
\tag{12}
\]

To draw a pair, choose i uniformly, choose a relation with these probabilities, then choose j uniformly among the labels in that relation to i. Both source marginals remain uniform.

### New proposition F04-N2 — An exact five-preparation transform

An equivalent strategy separately measures the five relation-class means Y_s(R)=R V_s(R)/C. Each class itself is a positive joint ensemble with uniform marginals:

\[
\Pi^{(s)}_{ij}=\frac{\mathbf1_{i\cdot j=s}}{Nn_s}.
\tag{13}
\]

The mode responses follow from

\[
\boxed{
F_l(R)=\frac1{Nd_l}\sum_s n_s c_l(s)Y_s(R).
}
\tag{14}
\]

For vertex sources F_0=1 and F_l=f_l. Proof: the exact identity

\[
\sum_s\frac{n_s}{N}c_l(s)c_m(s)=d_l\delta_{lm}
\tag{15}
\]

is projector orthogonality expressed through the five classes. Inserting Y_s=1+sum c_l(s)f_l proves (14).

With x_s=sqrt(n_s/N)Y_s and z_l=sqrt(d_l)F_l, the transform is the real orthogonal matrix

\[
O_{ls}=\sqrt{\frac{n_s}{Nd_l}}c_l(s),\qquad OO^T=I.
\tag{16}
\]

Its Euclidean condition number is one in these declared weighted coordinates. This is not a claim that every instrumental noise covariance is isotropic or that range estimation has no uncertainty. It states that the finite algebraic separation itself need not invert the ill-conditioned four-exponential Hankel matrix of the old single-curve design.

This is an exact spectral projection implemented with positive source preparations and linear postprocessing. It is not a claim that the individual fields are switched off in each trial or that the graph is uniquely identified by this spectrum.

## 7. New proposition F04-N3 — Finite pinned sources preserve the separation

S3 already specifies a stationary defect preparation. Put G_a=(L+aI)^(-1), a>0. Its probability profile centred on label i is the i-th column of

\[
Q_a=\frac{G_a\circ G_a}{D_a},\qquad
D_a=(G_a^2)_{ii}=\frac1N\sum_\lambda\frac{d_\lambda}{(\lambda+a)^2},
\tag{17}
\]

where the circle denotes entrywise multiplication. This is the normalized square of the resolvent wavefunction, not an assumed delta-local source.

Q_a is symmetric, nonnegative and doubly stochastic. Each entry depends only on the root-relation class. The five class matrices in section 6 span all such matrices, so

\[
Q_a=\sum_\lambda h_\lambda(a)P_\lambda,\qquad h_0(a)=1.
\tag{18}
\]

Every h_lambda(a) is positive for finite a>0. To see strict positivity without inferring it from numerical eigenvalues, for any nonzero real v and diagonal D_v,

\[
v^T(G_a\circ G_a)v
=\operatorname{Tr}(G_aD_vG_aD_v)
=\|G_a^{1/2}D_vG_a^{1/2}\|_F^2>0.
\tag{19}
\]

The final inequality uses invertibility of G_a and D_v nonzero. Since Q_a is strictly positive and stochastic, its other eigenvalues are also strictly smaller than one. These inequalities are exact for finite pinning; h_lambda tends to zero as pinning is removed and to one in the infinitely localized limit.

For two fixed pinned depths a,b, the measured internal kernel becomes Q_a K Q_b. Equations (8)–(14) consequently select

\[
\boxed{
F_l(R)=h_l(a)h_l(b)\frac{e^{-\kappa_lR}}{1+\eta l}.
}
\tag{20}
\]

No other mode leaks into the readout. Pinning changes the amplitude, not the recovered rate. The one-source quantum mixtures are also equal between the plus and minus protocols: each label i is chosen with the same probability and the same local pinned state is supplied. The difference is in the pair preparation.

For a=10 the computed attenuation factors are approximately

\[
(h_{28},h_{48},h_{58},h_{60})
=(0.9078781,0.8823139,0.8732107,0.8715820).
\]

The source's mass positivity, source maintenance and negligible-backreaction conditions remain those of the supplied matter action. A physical implementation must supply that source family; the calculation does not manufacture a laboratory preparation from a label name.

## 8. Unknown fixed spherical size changes only amplitude

S3 proves that a compact normalized spherical source contributes, outside its support, the factor

\[
H_\rho(\kappa)=\int d^3r\,\rho(r)\frac{\sinh(\kappa r)}{\kappa r}>0
\tag{21}
\]

multiplying e^(-kappa R)/R. Two separated sources give the product of their factors. Therefore the filtered response is

\[
\boxed{
F_l(R)=A_l e^{-\kappa_lR},\qquad
A_l=\frac{h_l(a)h_l(b)}{1+\eta l}
H_{\rho_A}(\kappa_l)H_{\rho_B}(\kappa_l)>0.
}
\tag{22}
\]

The amplitude can be unknown. It must be fixed across separations and preparation classes. Non-overlap, spherical profiles, separation of internal and spatial preparation, and a common depth a,b across labels are the relevant supplied conditions. Size changes during the scan, deformation correlated with class, or a source profile outside the five-class spectral family require an enlarged model.

Two exact positive measurements now give

\[
\boxed{
\kappa_l=-\frac{\log[F_l(R_2)/F_l(R_1)]}{R_2-R_1}.
}
\tag{23}
\]

Unknown fixed localization and spherical size cancel. For actual potentials use F_l obtained from R V/C, not V alone; otherwise the geometric 1/R factor would contaminate the rate. For actual measurements use a multi-separation fit and propagated covariance, not a log of noise-dominated or sign-fluctuating estimates.

## 9. Executed finite-source example

The example fixes mu=1, eta=1/20, both pinning parameters a=b=10, and both uniform spatial ball radii 0.05. All lengths use one model unit. R1=0.2 and R2=0.6 are outside both sources. Mean responses are calculated by summing over the positive five-class probabilities, rather than directly inserting the desired single exponential into the inversion.

| Graph level | Filtered response at R=0.2 | At R=0.6 | Recovered inverse range |
|---|---:|---:|---:|
| 28 | 0.174460270710558 | 0.044497674909459 | 3.415650255319869 |
| 48 | 0.108760812778330 | 0.024196616135366 | 3.757345746510906 |
| 58 | 0.091083303734767 | 0.019476641318031 | 3.856396617542704 |
| 60 | 0.088187879928847 | 0.018732803769776 | 3.872983346207412 |

The same procedure was checked over 144 mode cases: three mu values, four eta values, three paired source preparations and four modes. Maximum relative inverse-range error was about 4.53e-14 in ordinary double precision. These are noiseless model checks, not precision claims for an experiment.

The curves in `figures/separated_field_modes.png` are generated from the recorded data. Their vertical scale is logarithmic, so each isolated exponential appears as a straight line. The two closest rates remain physically close; they are no longer hidden in the same summed signal.

## 10. The range constraints can be tested without dividing small differences

The previously derived range law is

\[
\ell_\lambda^2=\kappa_\lambda^{-2}
=\frac\eta{\mu^2}+\frac1{\mu^2\lambda}.
\tag{24}
\]

S3 derives the ratios 29/7 and 25/4. Instead of dividing noisy differences, retain the equivalent linear null tests

\[
\boxed{
\begin{aligned}
R_1&=7\ell_{28}^2-36\ell_{48}^2+29\ell_{58}^2=0,\\
R_2&=4\ell_{48}^2-29\ell_{58}^2+25\ell_{60}^2=0.
\end{aligned}}
\tag{25}
\]

Their covariance is A Sigma_ell A^T for the displayed two-by-four coefficient matrix A. This retains the full uncertainty rather than hiding it in a ratio of small quantities. Two assigned levels determine mu and eta; the other levels test the selected kinetic law. With controlled preparation, the graph-level label is supplied by the filter and is not guessed by sorting nearly equal recovered rates.

### New explicit mutation diagnostic

For the broader positive kinetic family Z=I+eta L+zeta L^2,

\[
\ell_\lambda^2=\frac{\eta+\lambda^{-1}+\zeta\lambda}{\mu^2},
\qquad
\boxed{(R_1,R_2)=\frac\zeta{\mu^2}(150,10).}
\tag{26}
\]

This follows by applying A to the three vectors 1,1/lambda,lambda. Thus a nonzero residual in that fixed direction is consistent with this particular extra kinetic term; a residual elsewhere needs another explanation. Agreement does not uniquely identify E8, nor does it exclude another graph or source model with identical relevant response. Both zero tests and the mutation response were checked exactly and at nine numerical parameter settings.

## 11. The same filtering must be carried into force and phase correctly

Linearity permits the fixed source-class transform to commute with differentiation or a calibrated potential difference. If F_l(R)=A_l exp(-kappa_l R), the corresponding normalized radial-force component is

\[
F_l(R)(1+\kappa_lR).
\tag{27}
\]

For the parent quasistatic matter-wave arrangement, the isolated phase contribution is

\[
-\frac{\mathcal C T}{\hbar}
\left[\frac{F_l(R_1)}{R_1}-\frac{F_l(R_2)}{R_2}\right].
\tag{28}
\]

There is no separate fitted phase gate. Gauge/endpoint conventions and common apparatus phases must be handled as in the parent experiment.

Averaging raw fringes is different: in general the average of cos(phi) is not cos of the average phi. The exact filter applies to the stated linear potential/force response or properly estimated unwrapped class phase. A nonlinear count likelihood should retain each preparation class rather than pretending a signed sum of fringe probabilities is itself a phase. A destructive check in the fresh suite explicitly distinguishes these operations.

## 12. Noise and preparation are part of the state of the experiment

The algebraic result solves signal mixing under the prescribed source controls, not every source-control problem.

For randomized plus/minus ensembles and n independent runs per sign,

\[
\operatorname{Var}(\widehat F_l)=
\frac{\operatorname{Var}(Y_+)+\operatorname{Var}(Y_-)}{4n}
\tag{29}
\]

before instrumental noise or correlations between runs. At R=0.2 in the recorded pinned finite-size example, a 10 percent standard error on the *signal alone* requires roughly 3,630; 9,419; 13,450; and 14,351 runs per sign for levels 28,48,58,60, respectively, from label randomization alone. These are variance-based standard errors, not confidence intervals or rate-precision requirements. Instrument noise and two-distance inversion require their own propagation.

The five-class strategy can avoid random mixing of different class responses within one ensemble. Under the idealized assumption of equal independent per-trial linear-readout variance sigma^2, allocate n_s=n_total*(population_s/N) repetitions to each class. The exact transformed covariance is

\[
\operatorname{Cov}(\widehat F_l,\widehat F_m)
=\frac{\sigma^2}{n_{\rm total}d_l}\delta_{lm}.
\tag{30}
\]

Proof: apply the transformation matrix in (14) to the diagonal class-mean covariance and use (15). Real class-dependent errors, reference correlations, drift and integer allocations alter that covariance; the exact transform remains usable with the actual covariance.

Preparation errors cause leakage. For example, a ten-percent mixture of the level-60 filter into the level-28 filter gives (1-epsilon)F_28+epsilon F_60. A single-exponential estimate is then biased. The recorded point-source example returns kappa=3.439734913660872 rather than 3.415650255319866. This failure is a source-control error, not a change in the gauge spectrum.

If an experimentally calibrated mixing matrix relates intended filters to actual ones, one may invert it when identifiable, or fit it jointly with independent calibration. It must not be adjusted separately at each separation to enforce the desired rates. Unknown or uncontrollable internal labels return the task to the original source/inference limitation.

## 13. A reusable theorem beyond this particular graph

F04-N1 uses a real symmetric projector, P1=0, and a known diagonal bound; it does not need a drawing of the E8 roots. Constant diagonal d/N gives the particularly simple balanced response 1 +/- f_l. A nonuniform graph can use any sufficiently small coefficient epsilon obeying |epsilon P_ij/N|<=1/N^2, retaining positive distributions with uniform marginals. The isolated amplitude then changes by the known normalization.

The E8 content enters through its exact projectors, five relation classes, dimensions, finite pinning algebra and assigned range levels. Spectral filtering and orthogonal transforms have established mathematical ancestry. No exhaustive novelty or priority claim has been made for this general linear-algebra construction. What is added here is its explicit use as a positive, source-marginal-preserving preparation and readout for the recovered physical model, with finite-source propagation and exact controls.

## 14. Verification and source custody

The recovered archives were inspected before execution and retained unchanged. Executions ran in separate working copies. The original scripts write their historical document date into some reports; each fresh execution therefore has an additional wrapper record with its actual UTC timestamp, command, exit status and code hash. Historical dates are not being passed off as fresh-run timestamps.

| Suite | This pass's execution |
|---|---|
| Original sourced-network verify.py | 125 source-defined groups, passed |
| Original gauge-stability verify.py | 78 source-defined groups, passed |
| Original gauge enclosure recheck | Both stored intervals reproduced at 80 digits |
| Original source-response verify.py | 100 source-defined groups, passed; includes 80/100-digit checks |
| Fresh Pass04 suite | 24 named methods, passed in normal and optimized Python |

Fresh scopes include 240 exact doubled-coordinate roots; 57,600 ordered root pairs; 25 exact projector products; all 460,800 entries of eight positive pair distributions; 40 exact mode-isolation comparisons; five rational pinning preparations; direct 240-by-240 matrix controls; 144 noiseless rate-recovery cases; the exact five-class transform and its covariance; nine five-class finite-source comparisons; and explicit source, kinetic and nonlinear-readout failure controls. Shared objects are reused across tests and are not counted as independent discoveries.

The original full triangle certificate is reproduced by the inherited sourced/stability suites. The fresh filter suite independently checks the vertex spectrum and projector algebra; it does not claim a second independent topological algorithm.

## 15. Programme consequence

Pass03 established that composition can make a previously hidden relation active in later body motion. Pass04 now implements a related distinction in the recovered source-field model: identical individual source marginals do not determine the interaction; the joint preparation does. Once that joint state is retained, it can be used constructively to separate the exact modes that the original all-at-once readout concealed.

The dependency chain is:

**specified source and gauge action -> exact graph modes -> stability and allowed source preparation -> retained pair correlation -> mode-selective response -> fixed-profile range recovery -> cross-observable tests.**

This is a completed theoretical and computational pass at that stated scope. It is not a claim that the whole field programme is experimentally closed. The graph/matter realization, physical source control, radiative matching and experimental precision remain explicitly attached to their proper downstream tasks, not used to erase the exact derivations.

Pass05 is the queued geometry, spacetime, clock and CCC reconciliation. Atomic current assignments and quantum response continue in Pass06; universal gravity/vacuum identification and cosmological routing continue in Pass07. Pass09 retains the independent evidence and dependency audit. The completion board tracks delivered passes, not a percentage of physical truth.

## Sources

**S1.** Joseph Shields, *From Internal Agreement to a Sourced Long-Range Field*, Forward Derivation Pass03, 20 September 2026. Original package `UM_Forward_Derivation_Pass_03.zip`; underlying methods later collected as *Collective Fields and Source Response on the E8 Root Graph*. Relevant sections: finite graph, triangle-cycle closure, kinetic mutation, source Green function.

**S2.** Joseph Shields, *Stability and Low-Energy Signatures of an E8-Indexed Abelian Gauge Theory*, 20 September 2026. `E8_Gauge_Theory.md`; original research package. Theorems 1–4 and Appendices A–B.

**S3.** Joseph Shields, *Source Selection and Range Tests in an E8-Indexed Gauge Theory*, 20 September 2026. `E8_Source_Response.md`; original research package. Sections on pair correlations, homogeneous source selection, defect pinning, finite source moments, exterior rates, and inference.

**S4.** Joseph Shields and Astra, *Continuance — Interaction Pass03*, 10 October 2026. Previous completed mechanical composition/recovery pass. It supplies the continuing question, not an algebraic derivation of S1's field action.

**P1.** N. Kan and K. Shiraishi, *Divergences in QED on a Graph*, arXiv:hep-th/0409268v2; Journal of Mathematical Physics 46, 112301 (2005), DOI 10.1063/1.2109687. Primary paper consulted for graph-gauge ancestry. Not used as proof of the new pair-preparation construction.

**P2.** W. Lucha and F. F. Schöberl, *The Spinless Relativistic Yukawa Problem*, arXiv:1410.5241; International Journal of Modern Physics A 29, 1450195 (2014), DOI 10.1142/S0217751X14501954. Sections 2.2–3.2: relativistic Coulomb bounds and exponential collapse witness. The quoted calibration-specific eta values come from S2 and fresh execution, not from P2.

See `SOURCE_CROSSWALK.md`, `audit/`, and `sources/metadata/` for exact file identifiers, hashes and execution records.
