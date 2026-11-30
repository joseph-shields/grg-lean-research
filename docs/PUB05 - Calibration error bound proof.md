# PUB05 Theorem 7.1 — calibration error bound

**Status: Lean checked.** The exact source schedule, physical-state radius, least singular value, raw trace-distance bound and calibrated noise-only bound are kernel checked. The numbered theorem is complete within the model stated below.

## Source and model

The frozen manuscript is sources/PUB05/source/paper.tex, Theorem 7.1, lines 264–279. Its nominal map $M$ is the exact fifteen-by-fifteen matrix of Theorem 5.1. The perturbation $D$ and observation error $e$ are arbitrary real linear controls and vectors. Vector norms are Euclidean, and operator norms are induced Euclidean norms.

Lean maps the exact rational source matrix and inverse into bounded linear operators $M$ and $K$ on $\mathbb R^{15}$. The rational inverse identity proves $KM=MK=I$, tying the analysis to the source schedule.

## Coordinate and physical-state bounds

For $y=(M+D)v+e$, applying the nominal inverse gives

$$
Ky-v=K(Dv+e),\qquad
\|Ky-v\|_2\leq\|K\|_2(\|D\|_2\|v\|_2+\|e\|_2).
$$

For a positive unit-trace two-spin state, the eigenvalues of its density matrix are nonnegative and sum to one, so $\operatorname{tr}(\rho^2)\leq1$. The complete Pauli-product basis gives

$$
\operatorname{tr}(\rho^2)=\frac{1+\sum_{i=1}^{15}v_i^2}{4}.
$$

The source's coordinate ordering is matched explicitly. Therefore $\|v\|_2\leq\sqrt3$ for every physical input.

The least singular value is defined by $s_*=\inf_{\|x\|_2=1}\|Mx\|_2$. Compactness of the unit sphere lets the exact inverse $K$ attain its norm. Normalizing an extremizing inverse image proves $s_*=1/\|K\|_2$. Thus

$$
\|Ky-v\|_2\leq\frac{\|e\|_2+\sqrt3\|D\|_2}{s_*}.
$$

For every unit vector $x$, the triangle inequality gives $\|(M+D)x\|_2\geq\|Mx\|_2-\|D\|_2$, hence $s_{\min}(M+D)\geq s_*-\|D\|_2$. If $\|D\|_2<s_*$, the perturbed map is injective and, in equal finite dimensions, bijective. A calibrated solution satisfying $(M+D)\widetilde v=(M+D)v+e$ obeys

$$
\|\widetilde v-v\|_2\leq
\frac{\|e\|_2}{s_*-\|D\|_2}.
$$

## Trace-distance bridge

For a Hermitian four-by-four matrix $A$, the trace norm is the sum of the absolute values of its four real eigenvalues. Cauchy–Schwarz and the spectral theorem give

$$
\|A\|_1^2=\left(\sum_{j=1}^4|\lambda_j|\right)^2
\leq4\sum_{j=1}^4\lambda_j^2
=4\operatorname{tr}(A^2).
$$

The Pauli-product basis supplies the exact identity

$$
\operatorname{tr}\bigl((\rho(u)-\rho(v))^2\bigr)
=\frac14\|u-v\|_2^2.
$$

Thus $\|\rho(u)-\rho(v)\|_1\leq\|u-v\|_2$. Dividing by two converts both coordinate bounds into the source's trace-distance bounds. Lean also proves that the source-coordinate reconstruction of the true positive unit-trace input equals that input exactly. The raw reconstruction is Hermitian and may be nonpositive; positivity is not used in this trace-norm step.

## Evidence and scope

The main theorem is source_readout_control_error_theorem in Continuance/SpinReadout/CalibrationTraceDistance.lean. Its dependencies are CalibrationBound.lean, CalibrationPhysical.lean and CalibrationSingular.lean. It includes the physical-state identity, nominal trace-distance bound, calibrated bijectivity, perturbed singular-value floor and calibrated noise-only trace-distance bound. The source assumes arbitrary real $D$ and $e$; it does not claim a statistical confidence interval or a positive raw estimate.

The separate tools/check_pub05_singular.py parses the frozen rational CSVs, checks both inverse products exactly, and evaluates $s_*$ numerically as approximately **0.191389834398**, agreeing with the printed decimal. Its receipt is verification/computations/PUB05-singular-value.json. The floating-point evaluation checks the decimal; the minimum-gain identity and error inequalities are Lean proofs. Independent specialist review and experimental validation remain open programme tasks.
