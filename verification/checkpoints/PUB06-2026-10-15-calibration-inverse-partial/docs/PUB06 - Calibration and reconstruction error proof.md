# PUB06 — calibration and reconstruction error

**Result:** [[PUB06 - Quadrupole Recovery from Orbital Precession#Theorem 7.2 — Calibration and reconstruction error|Theorem 7.2]].

**Status:** Partial. Lean checks both printed inverse-error conclusions and the full-rank perturbation condition for an exact finite-dimensional least-squares design. The direction-and-gain estimate for the orbital readout blocks remains open.

## Exact inverse-error argument

Let $D$ be a full-column-rank design and let $s>0$ be a certified lower gain: $s\|x\|\le\|Dx\|$ for every parameter vector $x$. In the paper $s$ is the smallest singular value $s_{\min}(D)$. Write $E$ for a perturbation with its operator norm $\|E\|_2$, and suppose the actual data are $(D+E)q+e$.

`profilePseudoInverse` is the checked $(D^TD)^{-1}D^T$ least-squares inverse. `profile_fitted_norm_le` proves $\|DD^+z\|\le\|z\|$ from the exact orthogonality of the least-squares residual. The estimate therefore obeys

$$
\|D^+((D+E)q+e)-q\|
\le \frac{\|e\|+\|E\|_2\|q\|}{s}.
$$

This is `nominal_calibration_error_div_bound`. It uses only the observed-data model, the full-column-rank inverse and the lower-gain certificate.

`calibrated_design_lower_gain` proves $(s-\|E\|_2)\|x\|\le\|(D+E)x\|$. Thus if $\|E\|_2<s$, `calibrated_design_injective` proves $D+E$ still has full column rank. Its **actual** pseudoinverse then satisfies the noise-only bound

$$
\|(D+E)^+((D+E)q+e)-q\|
\le\frac{\|e\|}{s-\|E\|_2},
$$

as `calibrated_noise_error_div_bound` proves. These are deterministic statements; they do not assume a distribution for $e$. They also do not turn $\|q\|$ into an observed or certified value.

## Open source-bound clause

The manuscript gives a more specific bound on the design perturbation: for each unit normal, direction difference $\delta_i$ and multiplicative gain error $\gamma_i$, its Cartesian plane-readout block bound is $2\delta_i+|\gamma_i|/\sqrt2$, followed by a root-sum-square bound across blocks. That estimate, including the exact Frobenius-to-Cartesian operator norms and the fixed tangent-coordinate projection, has **not** yet been checked in Lean. The generic inverse theorems above do not prove this physical block estimate. Theorem 7.2 stays partial.

The source manuscript and supplement are unchanged.
