# PUB06 — calibration and reconstruction error

**Result:** [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 7.2 — Calibration and reconstruction error|Theorem 7.2]].

**Status:** Lean checked for the printed direction-and-gain design bound, the nominal inverse error, and the calibrated rank and noise-only error clauses. The norm statement uses the manuscript's stacked Cartesian plane readings and Frobenius-orthonormal five tensor coordinates. All normal directions are unit length, as stated in the paper.

## What the design measures

For a symmetric trace-free tensor $Q$ and unit direction $n$, one plane returns $D_nQ=P_nQn$, where $P_n=I-nn^T$. `planeReadout` is this actual Cartesian vector. `calibrationCoordinateTensor` uses the paper's five Frobenius-orthonormal coordinates; Lean proves its squared Euclidean coordinate norm equals $\operatorname{tr}(Q^2)=\|Q\|_F^2$. `stackedCartesianPlaneDesign` collects the actual readings, and `calibrationCartesianDesign` is the resulting linear operator from those five coordinates to the stacked Cartesian data.

## Direction and gain error

Lean checks the exact identity

$$
D_mQ-D_nQ=P_mQ(m-n)+(P_m-P_n)Qn.
$$

It proves $\|Qv\|\le\|Q\|_F\|v\|$ by Cartesian Cauchy–Schwarz. An exact three-vector Gram identity gives the sharp $\|(P_m-P_n)v\|\le\|m-n\|\|v\|$ for every pair of unit $m,n$. Plane projection itself cannot increase Euclidean norm. Together these give $\|D_mQ-D_nQ\|\le2\|m-n\|\|Q\|_F$.

For **every** unit normal, not just the six printed balanced axes, Lean proves $\|D_nQ\|\le\|Q\|_F/\sqrt2$. The proof uses the source's symmetric outer-product adjoint and a finite Frobenius Cauchy–Schwarz certificate. Splitting $(1+\gamma)D_m-D_n$ into a direction term and a gain term therefore gives

$$
\|(1+\gamma)D_mQ-D_nQ\|
\le\left(2\|m-n\|+\frac{|\gamma|}{\sqrt2}\right)\|Q\|_F.
$$

`stacked_cartesian_plane_error_norm_sq` shows that the squared norm of the actual stacked error is exactly the sum of its block energies. `calibration_cartesian_design_operator_bound` turns this pointwise inequality into the printed operator bound

$$
\|\widetilde D-D\|_2\le
\left[\sum_i\left(2\delta_i+\frac{|\gamma_i|}{\sqrt2}\right)^2\right]^{1/2}=\varepsilon_D.
$$

Here $\delta_i=\|\widetilde\ell_i-\ell_i\|$ uses consistent orientation. `fixed_orthogonal_projection_operator_norm_le` proves that any fixed orthogonal data projection cannot enlarge the operator bound, covering the nominal tangent-coordinate step after an orthonormal frame is chosen. No direction or gain is assumed known from the observations.

## Inverse and rank bounds

For a full-column-rank design $D$, `profilePseudoInverse` is the actual $(D^TD)^{-1}D^T$ least-squares inverse. `profileSmallestGain` is defined as $1/\|D^+\|_2$. Lean proves it is positive, satisfies $s\|x\|\le\|Dx\|$ for every $x$, and is the **largest** constant with that property. This is the variational characterization of the smallest singular gain $s_{\min}(D)$.

With actual data $(D+E)q+e$, the nominal estimate obeys

$$
\|D^+((D+E)q+e)-q\|
\le\frac{\|e\|+\|E\|_2\|q\|}{s_{\min}(D)}.
$$

If $\|E\|_2<s_{\min}(D)$, Lean proves $D+E$ remains injective and its **actual** pseudoinverse has noise-only error at most $\|e\|/[s_{\min}(D)-\|E\|_2]$. These are deterministic claims; no noise distribution is used. An independent bound on $\|q\|$ or a justified enclosure is still needed to turn the nominal bound into an absolute observed-data certificate.

The manuscript and supplement were not edited. Physical calibration, observation likelihoods and independent specialist review remain separate from this exact measurement-design theorem.
