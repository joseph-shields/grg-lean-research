# Continuance — Black Space Scale Law (BSSL 0.1)
**15 October 2026 · Proposed constitutive rule · Additive research note · No data fit claimed**

## OPEN — What scale means

We distinguish (a) a physical *source* body, (b) a dynamical *background* capable of propagating local changes, and (c) a *distance/readout* arising from calibrated comparison. These are not identical by definition. The metric scale is not determined solely by an arbitrary count of distinctions; the user's CCC analysis requires independently normalized scale-bearing information.

The construction separates a cosmological background factor `a(t)` from a *dimensionless local scale departure* `b(x,t)`. In a specified cosmological frame/slicing:

\[
\boxed{S_{\mathrm{BG}}(x,t)=a(t)\exp[b(x,t)]},\qquad
\boxed{\frac{d}{dt}\ln S_{\mathrm{BG}}=H+\frac{db}{dt}},\quad H=\dot a/a.
\]

The derivative uses a declared worldline or slicing; it is not an absolute motion through ether. In a candidate geometrical model we may place the local mode in a conformal metric `g_candidate = exp(2b) g_base`, where the baseline metric already contains the cosmological scale factor `a(t)`. **Do not multiply by `a` twice.** This scale-only extension cannot by itself reproduce all GR curvature and lensing.

## SIFT — A causal background response law

Declare a new physical hypothesis for the local field in a nearly Minkowskian patch:

\[
\boxed{(\nabla^2-c^{-2}\partial_t^2-L_{\mathrm{BG}}^{-2})b
=(4\pi G\alpha/c^2)\rho_D.}
\]

- `b`: dimensionless background scale displacement. A region without matter may carry homogeneous/free solutions of the field equation.
- `L_BG`: length scale. **Working hypothesis:** choose the CCC asymptotic normal curvature scale `L_BG = sqrt(3/Lambda)` (~1.66e26 m for the supplied illustrative Lambda). This equality is a choice to test, not a result of CCC.
- `alpha`: single universal dimensionless source coupling; *not inferred* from the pilot.
- `rho_D`: independently calibrated local **physical source density** (kg/m³). For the first limit it is conventional mass density, *not* arbitrary semantic meaning, information capacity, or entropy. An extension would have to explicitly identify a new physical source variable, its units, and its conservation law.
- For full covariance, dust mass density may be replaced by `-T^a_a/c²` as a simple stress-trace prototype, where `T^a_a` is the matter stress-energy trace under signature (-+++). Generic matter, vacuum energy, compact objects, and field backreaction require consistent sourcing and boundary conditions. The simple demonstration below stays in a weak-field static exterior.

The wave operator has causal characteristics with speed `c`; a time-dependent object must be treated by retarded evolution, not instantaneous replacement of `r` by its moving position.

## DEDUCE — Exact exterior static limit for the declared linear equation

With stationary compact source of gravitational mass `M`, outside the source the equation is the Yukawa/Helmholtz equation. With a decaying exterior condition:

\[
\boxed{b(r)=-\alpha\frac{GM}{c^2r}e^{-r/L_{\mathrm{BG}}}.}
\]

At `r << L_BG`, `b(r) ≈ -alpha GM/(c² r)` and `S_BG/a ≈ 1+b` for `|b| << 1`. The static source mass is a calibrated monopole; for a black hole the exterior has vacuum stress, with source strength supplied by matched compact-object boundary data rather than literally locating matter inside the horizon.

If **in addition** all test bodies couple to `g_candidate=exp(2b)g_base`, the *extra* weak-field acceleration compared to the baseline geometry is approximately

\[
\boxed{\mathbf a_{\mathrm{BG}}=-c^2\nabla b},\qquad
\boxed{a_{\mathrm{BG},r}=-\alpha\frac{GM}{r^2}
\left(1+\frac{r}{L_{\mathrm{BG}}}\right)e^{-r/L_{\mathrm{BG}}}.}
\]

This is a standard Yukawa-form additional interaction, **not** a derived replacement for Einstein gravity, and not a universal speed through an absolute background. The baseline metric must not count the scalar contribution a second time. Matter coupling and full field-energy conservation are needed for a complete interacting theory. If `alpha=0` the candidate reduces to its baseline. An exactly isotropic, isolated source cannot self-accelerate in a preferred direction; directional field momentum/boundary asymmetry would be needed for a self-ping mechanism.

### Worked values — the two-object experiment

10-solar-mass black hole, separation `r=3,000,000,000 km` = `3e12 m`, `L_BG=sqrt(3/1.09e-52) m`. Static, weak-field source solution (not motion integration):

- `b/alpha ≈ -4.922e-9`.
- `S_BG/a = exp(b)`; for the *demonstration* `alpha=1`, its fractional departure from 1 is `≈ -4.922e-9`.
- Added radial acceleration per unit `alpha` if matter conformally couples: `≈ -1.475e-4 m/s²`.
- At a fixed distance, black-hole and Earth source amplitudes differ in direct proportion to mass (~3.33 million), **not** in their translational speed.

For an approximately Newtonian two-body straight-line test at this separation, the corresponding scalar interaction would change the radial escape-speed threshold from **29.74 km/s at alpha = 0** to **31.20 km/s at alpha = 0.10** (if the scalar affects both bodies reciprocally and the large-`L_BG` approximation is used). This is a conditional prediction of an **additional attractive interaction**, not of a black hole independently accelerating itself through a universal background.

For `L_BG` at the CCC cosmic length, `r/L_BG` at 3e12 m is only about 1.8e-14: the finite-range factor is essentially 1. This weak-field law looks almost exactly like an added Newtonian gravitational potential across planetary distances. **That is an identifiability problem, not positive evidence for black space.** Any real `alpha` must be bounded by independent precision gravitational tests, and original observations must distinguish the field from familiar gravity.

## SCALE RECOVERY — Measure b rather than declare it

From the CCC recovery algorithm, take an independently calibrated measurement channel with a verified conformal weight `w_i`, with `Q_i^obs=Q_i^base exp(-w_i b)` after independently modelling source/environment contributions. Then:

\[
\boxed{b_i=\frac1{w_i}\ln\left(\frac{Q_i^{\mathrm{base}}}{Q_i^{\mathrm{obs}}}\right)}.
\]

For statistically independent estimates `b_i` with uncertainties `sigma_i`, an inverse-variance consensus is

\[
\boxed{\hat b = \frac{\sum_i b_i/\sigma_i^2}{\sum_i1/\sigma_i^2}},\quad
\sigma_{\hat b}=\left(\sum_i\sigma_i^{-2}\right)^{-1/2}.
\]

The consistency test `chi²=sum((b_i-b_hat)/sigma_i)²` checks whether **one** local scale can reproduce the readouts. Correlated measurements require a covariance matrix; source-model values derived from the same spectra must not be double-counted as independent rulers.

**Pilot 01 status:** The eight JWST spectra and three astrometric sources currently do not provide multiple independent calibrated scale readouts of the same background at the same locations. No numeric `b` or `alpha` was fitted or measured. The script includes a *labelled synthetic* recovery test only.

## BARNARD 68 — An independent directional readout

The archived Barnard 68 worldline operator measures approaching pairs:
`c_ab=max(0,-rhat_ab · (v_b-v_a))`. It is invariant under exchange of the two labels and under addition of a shared uniform velocity; reversal of relative motion changes approach to separation. Any future field test can use this readout to examine whether nonzero `b` changes actual convergence histories beyond the known gas/thermal/gravitational dynamics. The archived 98 kyr, 128 kyr and 758 AU results are **not** rerun or improved by this mathematical note. The separately mentioned recent accuracy refinement is not in the accessible numerical records.

## CLOSE — Distinct status layers

1. **Exact given chosen equation:** static Yukawa profile, dimensional consistency, causal wave operator, algebraic CCC readout inversion and reciprocal exchange tests.
2. **Established ingredients used:** FLRW scale factor, metric calibration, wave equations, gravitating mass-source language.
3. **Proposed physical identification:** local `b` as an independent black-space mode, CCC background length reused as its range, universal matter coupling `alpha`.
4. **Unresolved:** derive `alpha` or stronger source distinction physically, construct a stress-energy consistent coupled theory, and demonstrate an observable residual not already fitted by Einstein gravity and ordinary astrophysics.

**Next falsification test:** Withhold independent lensing/timing/dynamical measurements, fit `alpha` and/or `L_BG` only to a predeclared subset, predict the withheld measurements. If `alpha=0` is adequate, the experiment has not detected the new mode. If candidate source responses fail a single consensus `b`, reject the single-scale version.

## Provenance within user's archive

- `CCC_Traversal_Arrow_and_Conformal_Metric_Realization_v5.tex`: weighted scale calibration / multiple readouts.
- `Physical_Geometry_from_Conformal_Data_Ductus_CCC.tex`: null cones, free fall, independent scale, asymptotic `sqrt(3/Lambda)` length.
- `UM_Rigor_Lift_2026-09-15.md`: distinction density and metric scale identifiability.
- `Weighing_Possibility_Space_through_Compact_Objects.tex`: possibility weight vs information capacity vs gravitational metric mass.
- `Continuance — Black Space Recovery Pilot 01/RESULTS.md`: observational pilot; no recovered unique background law.
- `Trajectory_Resolved_Cluster_Geometry_Barnard68`: directional worldline operator and archived trajectory results.

**Reproduce:** `python bg_scale_v01.py` (Python standard library; optional numpy/matplotlib for figure). The CSV tabulates the mathematical response *per unit alpha*, not observations.
