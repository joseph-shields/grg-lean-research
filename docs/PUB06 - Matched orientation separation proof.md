# PUB06 — matched orientation separation

**Result:** [[PUB06 - Quadrupole Recovery from Orbital Precession#Proposition 6.1 — Separation by paired orientation|Proposition 6.1]].

**Status:** Lean checked for the manuscript's matched normalized model and the explicit centered equal-covariance tangent-noise contract below.

## What the records mean

For one plane normal $n$, the positive record is $y_n+bP_n\omega$ and the negative record is $-y_n+bP_n\omega$, where $P_n=I-nn^T$, $y_n=P_nQn$ and the same nonzero $b$ is used in both. Lean checks the normal reversal signs from the underlying readout and projection maps. Half the difference is $y_n$; half the sum is $bP_n\omega$. The two formulas apply to the actual normalized vector records, not to unprocessed orbital rates.

The odd data determine $Q$ whenever the actual plane-observation map is injective. [[PUB06 - Plane-turn null space proof]] gives the source's geometric criterion for that completeness. Two nonparallel unit normals determine $\omega$, since the two projection kernels are different normal lines. Lean proves this uniqueness directly.

For the six printed golden-ratio axes, Lean proves $\sum_iP_i=4I$ from their exact second moment. Thus the even-data inverse is $(4b)^{-1}\sum_i z_{i,\mathrm{even}}$. This is a reconstruction formula using only measured even data.

## Noise and the two covariance factors

Let $e_{i,+}$ and $e_{i,-}$ be centered tangent errors. `PairedTangentCovariance` assumes each orientation has the same isotropic per-direction second moment $\sigma^2P_i$, zero second moment between distinct axes, and zero plus/minus cross moments. These are the exact second-moment consequences needed from the source's equal independent centered-noise description. `PairedCentered` records the means separately. A finite probability interpretation additionally takes nonnegative weights summing to one; the algebraic equalities do not require those unused hypotheses.

The odd noise $(e_+-e_-)/2$ and even noise $(e_++e_-)/2$ are tangent and each has covariance $(\sigma^2/2)P_i$; their cross moment is zero. The checked six-plane tensor inverse sends the odd noise to an STF error whose Frobenius-coordinate covariance is $(5\sigma^2/12)I_5$. The even inverse sends the even noise to $(4b)^{-1}\sum_i e_{i,\mathrm{even}}$. Since $\sum_iP_i=4I$, its vector-coordinate covariance is $\sigma^2/(8b^2)I_3$. Lean also proves both estimator errors have zero mean, so these second-moment identities are covariance identities.

`paired_odd_noisy_tensor_inverse` and `paired_even_noisy_rotation_inverse` bind those errors to the **actual noisy paired records**. The covariance theorems are `paired_odd_tensor_covariance` and `paired_even_rotation_covariance`; `paired_odd_even_cross_moment_zero` checks channel decorrelation. All are in `Continuance/OrbitalQuadrupole/MatchedReversal.lean` and audited by the proof verifier.

## Scope

The model requires matched $a,e,\mu$, one normalization/sign convention, common nonzero $b$, and a common rotation response. It does not identify the physical origin of every even signal. A mismatch can leak into the odd channel. The covariance is for the stated ideal centered tangent-noise model; correlated normalization or calibration errors require a different covariance contract. No empirical orbital data or independent physical review is supplied by these Lean proofs.
