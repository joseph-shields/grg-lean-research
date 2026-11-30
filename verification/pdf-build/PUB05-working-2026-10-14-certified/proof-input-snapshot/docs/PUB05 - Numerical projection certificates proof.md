# PUB05 — numerical projection certificates

**Status: certificate mathematics and source numerical witnesses Lean checked.** The exact projection algorithm is proved in [[PUB05 - Spectral simplex projection proof|the spectral proof]]. This page gives the posterior error theorem and a specific rounding case. [[PUB05 - Runtime projection certificate proof|The runtime checker]] now has a universal soundness proof and nine kernel-checked source certificates.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## A checkable error certificate

Let $A$ be the exact Hermitian input and $P$ a positive trace-one candidate. Choose a real scalar $t$ and verify the dual slack is positive:

$$
Z=tI-(A-P)\succeq0.
$$

The certificate gap is

$$
g=t-\operatorname{Re}\operatorname{Tr}((A-P)P).
$$

Lean proves $g\geq0$. For every physical competitor $\rho$,

$$
\|P-A\|_F^2+\|\rho-P\|_F^2\leq\|\rho-A\|_F^2+2g.
$$

The certificate therefore controls both excess loss and distance to the exact optimum $P_*$:

$$
0\leq\|P-A\|_F^2-\|P_*-A\|_F^2\leq2g,
\qquad
\|P-P_*\|_F\leq\sqrt{2g}.
$$

These statements are independent of how the candidate was produced. They require verified positivity, trace one and slack positivity. An approximate eigendecomposition alone does not discharge those premises.

## Why the certificate works

The trace of a product of two positive matrices is nonnegative. Applied to $Z\rho$, this gives

$$
\operatorname{Re}\operatorname{Tr}((A-P)\rho)\leq t.
$$

Subtracting the corresponding term for $P$ bounds the variational expression by $g$. Expanding the squared Frobenius loss gives the displayed inequality. Applying it to the checked exact minimizer gives the excess-loss and distance bounds. Lean proves the positive-product trace fact from the actual Hermitian spectral decomposition.

## Physical normalization with numerical columns

An approximate eigensolver's columns need not be assumed exactly unitary. For any complex column matrix $V$ and nonnegative real weights $p_i$, the exact reconstruction

$$
W=V\operatorname{diag}(p)V^*
$$

is positive. If its real trace $T$ is positive, then

$$
P=W/T
$$

is positive and has trace exactly one. Lean proves this without a unitary premise on $V$. If the resulting slack is also verified positive, the general posterior certificate applies.

This operation uses the exact values represented by the supplied columns and weights. Floating-point matrix multiplication used to store a final matrix has its own rounding error; that error must be checked or the exact reconstruction retained.

## An observed source rounding case

The frozen `two_spin.py` routine is run on the diagonal binary floating-point input written as `[0.1, 0.2, 0.3, 0.4]`. Each input and returned value is then interpreted as its exact binary rational. The current source-bound observation uses NumPy 2.5.3.

| Diagonal position | Observed returned real value |
|---|---|
| 1 | `0.10000000000000003` |
| 2 | `0.20000000000000004` |
| 3 | `0.30000000000000004` |
| 4 | `0.4` |

Lean proves the exact returned trace is

$$
\operatorname{Tr}R=1+\frac{5}{2^{55}}.
$$

Thus the observed returned matrix is not exactly trace one. The certificate preserves this failed exact-physicality check as evidence; successful approximate numerical checks do not erase it.

The input's exact trace is $1+2^{-55}$. Its exact nearest physical matrix is

$$
P_*=A-2^{-57}I.
$$

Lean proves that this candidate is positive, trace one and has zero dual gap. Hence it equals the exact spectral projection. It also proves the observed return's exact squared Frobenius error is

$$
\|R-P_*\|_F^2=\frac{33}{2^{112}},
\qquad\|R-P_*\|_F<10^{-15}.
$$

This is one checked numerical observation with a rigorous error bound. It does not prove a bound for other inputs or every numerical backend.

## Source binding and remaining work

`tools/check_pub05_projection_rounding.py` freshly runs the frozen source, checks its diagonal structure, interprets every input/output entry with exact binary rational arithmetic and compares both vectors with the Lean witness. It records source/proof/checker hashes and the NumPy version in `verification/computations/PUB05-projection-rounding.json`. The full verifier runs this check and records its receipt.

The runtime checker verifies rational positive-factor identities for candidate and slack positivity, and includes stored-output rounding in a proved distance bound. Its nine earlier records are exactly Hermitian. [[PUB05 - Hermitian input tolerance proof|The tolerance contract]] adds three deliberately non-Hermitian source inputs with exact target binding and an explicit admission/rejection policy. The 0.1c working edition now matches this checked admission contract; unrestricted backend success is not claimed. The sharper witness above remains a complete pointwise example.

## Formal evidence

- `ProjectionCertificate.lean`: `source_projection_posterior_certificate` gives the general error contract.
- `ProjectionNormalization.lean`: `source_normalized_weighted_projection_physical` proves physical normalization without exact unitarity.
- `ProjectionRoundingWitness.lean`: the observed trace defect, exact physical optimum and certified numerical error.

These modules live under `Continuance/SpinReadout/`. All public declarations are covered by the transitive axiom audit. The parent registered claim is Lean checked within the working edition's exact/quantitative scope in `claim-registry.json`.
