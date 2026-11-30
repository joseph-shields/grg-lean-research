# PUB03 — supporting claims and evidence

This working map tracks mathematical claims outside the eleven numbered results. The current 0.1r source-line sweep is recorded in [[PUB03 - Unnumbered assertions inventory|the clause inventory]]; its Lean, finite-calculation and external-premise labels remain distinct.

## Measurement interface and unit contract

**Source:** Frozen PUB03 `paper.tex`, lines 32–68; working source `sources/PUB03/source/paper.tex`. **Status:** The mathematical input contract and the exact tangent-space polarization identity are reviewed and Lean checked where indicated below. Conversion from physical instrument records into those inputs remains an external measurement task.

| Quantity supplied to the inverse | Mathematical meaning and units | Evidence boundary |
| --- | --- | --- |
| $t$ and spatial frame | One reference observer’s proper time, with a parallel-propagated orthonormal spatial frame; time unit $T$ | The frame and clock are model premises. Synchronization and frame calibration need physical evidence. |
| Labelled $X(t)$ and distances | Three independent infinitesimal connecting vectors in the $d=3$ physical case, measured in length $L$; the six exact tangent-space distances determine $G=X^TX$ | The exact polarization identity is Lean checked. Raw finite radar ranges require propagation, synchronization and finite-separation corrections before this identity applies. |
| $G,H=\dot G,K=\ddot G$ | A positive-definite $C^2$ Gram history and its first two derivatives, with units $L^2$, $L^2/T$, $L^2/T^2$ | The inverse assumes the full differentiable history; finite snapshots or a chosen interpolator supply additional prior information. Finite samples alone do not fix the tide. |
| Initial $W=X^T\dot X-\dot X^TX$ | A separate constant skew record, units $L^2/T$ | Conservation is Lean checked conditional on the symmetric Jacobi model. The value is not recovered from $G$ alone; its acquisition must be specified in an application. |
| $\mathsf T$ | Symmetric tidal output, units $T^{-2}$; in the paper’s curvature convention $\mathsf T^i{}_j=c^2R^{\hat i}{}_{\hat0\hat j\hat0}$ | This identifies the electric tidal operator in the chosen frame. It is not the full spacetime Riemann tensor and does not certify a physical curvature instrument. |

The [[PUB03 - Supporting claims and evidence#Six labelled distances determine the Gram matrix|polarization proof]] and [[PUB03 - Finite sampling and stability proof|finite-sampling proof]] give the exact mathematical evidence referenced in the table. The [Jacobi equation and transverse split in Cariglia et al. (2018), Eqs. (3.4) and (3.11)](https://link.springer.com/article/10.1140/epjc/s10052-018-6133-1) support the declared infinitesimal model. The [Puetzfeld–Obukhov (2016) abstract](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.93.044073) describes curvature determination with test-body deviation data; its full measurement conversion is not imported as a theorem here. A real-data application still needs a documented protocol for clock, ruler, probe labels, reference motion, propagation and force calibration, plus derivative/uncertainty controls. A PC simulation can test such a protocol against a stated synthetic model; it cannot establish those physical premises for an instrument.

## Six labelled distances determine the Gram matrix

**Source:** Frozen PUB03 `paper.tex`, lines 46–55, especially Equation (2.3) and the following sentence. The working source is `sources/PUB03/source/paper.tex`.
**Formal status:** Lean checked for actual squared Euclidean separations in the declared tangent-space model. This is an unnumbered supporting claim. Current numbered coverage across the seven papers is 66/66 after PUB04 Proposition 2.1 was updated to its precise continuous-decay statement.

Let $x_i$ be column $i$ of the three-dimensional coordinate matrix $X$. The three reference readings are $r_i=\lVert x_i\rVert^2$; the three pair readings are $p_{ij}=\lVert x_i-x_j\rVert^2$ for $(i,j)=(0,1),(0,2),(1,2)$. Expanding the square gives

$$
p_{ij}=r_i+r_j-2x_i\cdot x_j,
\qquad G_{ij}=x_i\cdot x_j=\frac{r_i+r_j-p_{ij}}{2}.
$$

Lean proves this identity for every pair of labels in every finite dimension. In dimension three it also proves that two labelled coordinate matrices with the same six squared readings have **the same complete Gram matrix**. Diagonal pair readings are zero and reversing a pair changes nothing, so the listed six readings cover all nine matrix positions. The proof is in `Continuance/TidalReconstruction/DistancePolarization.lean`: `gram_entry_from_squared_distances`, `pair_distance_squared_comm`, and `gram_eq_of_six_squared_distances`, with two definitions of the actual squared readings. All five declarations are registered for the transitive axiom audit.

This proves reconstruction of $G$ from exact tangent-space distances at one instant. It does not derive those distances from finite radar ranges, establish calibration or synchronization, recover $X$ uniquely, or recover a tide from one instant. The paper's separate caveat on raw ranges remains a physical input gate.

## The trace bound is not matrix ordering

**Source:** Frozen PUB03 `paper.tex`, lines 197–208, immediately after Theorem 5.1.
**Formal status:** The explicit local counterexample is Lean checked. The general trace theorem is [[PUB03 - Sharp trace minimum proof|proved separately]].

Set $X(t)=\operatorname{diag}(1+t,1)$, so $G(t)=\operatorname{diag}((1+t)^2,1)$ and $G$ is positive definite near $t=0$. The diagonal lift is ballistic, has zero skew record and zero tide. Lean checks the actual Gram identity, derivatives $H(0)=K(0)=\operatorname{diag}(2,0)$, positivity for $t>-1$, and the zero-skew material matrix. With the paper's constant skew choice,

$$
W=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
B_W(0)=\frac14(H-W)(H+W)-\frac12K
=\begin{pmatrix}1/4&-1/2\\-1/2&1/4\end{pmatrix}.
$$

Lean derives this matrix from the **actual material formula**, not from a typed answer. Its characteristic polynomial factors as $(\lambda+1/4)(\lambda-3/4)$; the vectors $(1,1)$ and $(1,-1)$ have eigenvalues $-1/4$ and $3/4$. The trace rises from zero to $1/2$, yet the quadratic form is negative on $(1,1)$, so $B_W(0)$ is not positive semidefinite. At $t=0$, $X(0)=I$, hence material and physical tidal matrices agree at that instant. The general complete inverse separately guarantees compatible motions for admitted positive Gram histories and constant skew records.

The checked declarations are in `Continuance/TidalReconstruction/NonLoewnerExample.lean`; `non_loewner_material_matrix`, `non_loewner_charpoly`, and `non_loewner_not_posSemidef` are the final calculation and order tests. This counterexample rules out upgrading the trace inequality to Loewner order or coordinatewise eigenvalue growth. It does not assert that every tide eigenvalue decreases.

## Rotating camera and false tide

**Source:** Frozen PUB03 `paper.tex`, lines 264–270, in “Frames, rulers and force attribution.”
**Formal status:** The matrix derivative identity and the complete static-cloud example are Lean checked. This is a coordinate-frame warning, not a measurement-calibration certificate.

For a differentiable orthogonal camera matrix $O(t)$ and physical connecting matrix $X(t)$, set $Y=OX$ and $\Omega_c=\dot O O^T$. Orthogonality gives $\dot O=\Omega_c O$. The checked product rule gives

$$
\dot Y=\Omega_cY+O\dot X,
\qquad
\ddot Y=O\ddot X+2\Omega_c\dot Y+(\dot\Omega_c-\Omega_c^2)Y.
$$

Rearranging yields the paper's correction $O\ddot X=\ddot Y-2\Omega_c\dot Y+(\Omega_c^2-\dot\Omega_c)Y$. Lean derives $\dot\Omega_c$ from the actual first and second derivatives of $O$; `rotating_camera_acceleration_identity` also proves that the named $\dot Y$ and $\ddot Y$ are the derivatives of the observed path. It does not simply assume the correction formula.

For the source example, take a physically static $X=I_3$ and $O(t)=R_z(\omega t)$. Then $X''=0$, so the physical tide is zero. Lean differentiates this exact rotation and proves

$$
-\ddot Y Y^{-1}=\operatorname{diag}(\omega^2,\omega^2,0),
\qquad W_{\mathrm{naive}}=2\omega
\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix}.
$$

The apparent tide is nonzero when $\omega\ne0$, while the naively inferred skew record is constant. `rotating_camera_static_corrected_zero` applies the full camera correction and returns zero acceleration for the same path. These declarations and their derivative helpers are in `Continuance/TidalReconstruction/RotatingCamera.lean` and source-bound in the registry. Actual frame calibration and force attribution remain physical premises.

## Time-dependent ruler and false tide

**Source:** Frozen PUB03 `paper.tex`, lines 272–275, immediately after the rotating-camera example.
**Formal status:** The general skew-scaling identity and exact exponential-ruler example are Lean checked.

If the observed coordinates are $Y=s(t)X$, then $\dot Y=\dot sX+s\dot X$. Substitution into the same skew pairing cancels the two $s\dot sX^TX$ terms:

$$
W_Y=Y^T\dot Y-\dot Y^TY=s(t)^2\bigl(X^T\dot X-\dot X^TX\bigr)=s(t)^2W_X.
$$

`ruler_observed_skew_scales` checks both the actual derivative of $Y$ and this identity for arbitrary differentiable real scales and square matrix paths, in every finite dimension. A time-varying scale therefore need not preserve a nonzero constant skew record.

For the paper's warning case, $X=I_d$ and $s(t)=e^{ht}$. The physical acceleration and skew record are zero, but Lean differentiates the exact observed path twice and proves

$$
W_Y=0\quad\text{for all }t,
\qquad -\ddot Y Y^{-1}=-h^2I_d.
$$

The inverse exists because $e^{ht}>0$. Thus even a **constant zero** inferred skew record does not certify a fixed ruler; for $h\ne0$, the naive tide is false and nonzero. The checked declarations are in `Continuance/TidalReconstruction/RulerDrift.lean`. A common constant scale is covered by [[PUB03 - Covariance proof|Proposition 4.2]], while calibration of a physical ruler remains an external premise.

## Whitened tidal representation

**Source:** The paragraph immediately following Proposition 4.1 in `sources/PUB03/source/paper.tex`.
**Formal status:** Lean checked under the stated positive-Gram, compatible-motion model. This is an unnumbered supporting claim; numbered coverage across the seven papers remains 65/66.

The source states that

$$C_W=G^{-1/2}B_WG^{-1/2}$$

is orthogonally similar to $T$, with orthogonal factor $Q=XG^{-1/2}$.

## Checked proof

1. For positive-definite $G$, define $S$ as the canonical positive square root of $G^{-1}$. Lean checks that $S$ is positive and symmetric, $S^2=G^{-1}$, $SGS=I$, and $S=(\sqrt G)^{-1}$. Thus $S$ is the manuscript's positive inverse square root.
2. Set $Q=XS$. The actual Gram identity $X^TX=G$ gives $Q^TQ=S X^TX S=SGS=I$. Since $Q$ is square, $QQ^T=I$ too.
3. [[PUB03 - Material tide and spectrum proof|Proposition 4.1]] supplies the actual identity $B_W=X^TTX$. Hence $C_W=SB_WS=Q^TTQ$. This proves symmetry and exact equality of characteristic polynomials, so the ordinary eigenvalues agree with multiplicity.

The source-level declaration `compatible_motion_whitened_tide` derives these identities for every time of an admitted compatible $C^2$ motion. Its helpers are `positiveGramInverseSqrt`, `positive_gram_inverse_sqrt_data`, `whitened_gram_factor_orthogonal`, and `whitened_material_tide_representation` in `Continuance/TidalReconstruction/Whitening.lean`. The registry binds the exact source paragraph and all five declarations to the transitive axiom audit in `verification/current-proof-receipt.json`. The manuscript's final sentence about implementation choices is numerical guidance; no numerical-performance claim follows from the algebraic theorem.

Supplied numerical checks remain computational evidence with their recorded domains. They do not replace the general finite-dimensional proof.

## Riccati equation and the trace bound

**Source:** Frozen PUB03 `paper.tex`, lines 190–195. **Formal status:** The kinematic identities and their Gram-data link are Lean checked; the historical citation and physical measurement premise remain separate.

Let $X(t)$ be an invertible twice differentiable matrix of labelled separations, with $V=\dot X$ and $\ddot X=-\mathsf T X$. Define the velocity gradient $L=VX^{-1}$, its symmetric part $D=(L+L^T)/2$, and its skew part $\Omega=(L-L^T)/2$. Differentiating the actual inverse and product gives

$$
\dot L=\ddot X X^{-1}-L^2,\qquad \dot L+L^2+\mathsf T=0.
$$

The cross terms between $D$ and $\Omega$ have zero trace. Because $\Omega^T=-\Omega$, $\operatorname{tr}(\Omega^2)=-\|\Omega\|_F^2$. Consequently

$$
\operatorname{tr}\mathsf T=-\frac{d}{dt}\operatorname{tr}L-\operatorname{tr}(D^2)+\|\Omega\|_F^2.
$$

This also makes the “shape data” statement explicit. Put $G=X^TX$ and $H=X^TV+V^TX=\dot G$.

The checked similarity identity $G^{-1}H=X^{-1}(L+L^T)X$ implies

$$
\operatorname{tr}L=\tfrac12\operatorname{tr}(G^{-1}H),\qquad
\operatorname{tr}(D^2)=\tfrac14\operatorname{tr}\bigl((G^{-1}H)^2\bigr).
$$

Thus the observed Gram history fixes the first two terms when its required derivatives exist; the nonnegative rotation norm gives the sign of the trace difference. The separately checked pairing identity is $W=X^TV-V^TX=2X^T\Omega X$. These statements use actual invertible matrix motion and the Jacobi equation. They do not infer physical force attribution from the Gram data. Lean declarations are in `Continuance/TidalReconstruction/RiccatiTrace.lean`, including `velocity_gradient_hasDerivAt`, `velocity_gradient_trace_kinematics`, `gram_rate_fixes_velocity_trace`, and `gram_rate_fixes_symmetric_square`.

## Force attribution and its physical premise

**Source:** Frozen PUB03 `paper.tex`, line 274. **Formal status:** The linear force-gradient ambiguity is Lean checked; whether an apparatus is in free fall is an external physical premise.

If a linear nongravitational force contributes $FX$ to acceleration, then $A=-\mathsf T X+FX$. For invertible $X$, interpreting the same acceleration as pure gravity gives $-AX^{-1}=\mathsf T-F$. If $\mathsf T$ and $F$ are symmetric, this apparent operator is also symmetric. For any symmetric shift $S$, replacing $(\mathsf T,F)$ by $(\mathsf T+S,F+S)$ leaves $A$ unchanged. The acceleration record therefore cannot identify the gravitational and force parts separately.

`Continuance/TidalReconstruction/ForceAttribution.lean` checks the apparent-operator formula, symmetry, and exact common-shift equality. Force calibration or a justified free-fall assumption must come from outside this inverse calculation; the proof makes no claim about a particular instrument.

## Flat caustic and the attained error bound

**Source:** Frozen PUB03 `paper.tex`, lines 344–359; the exact bound is Proposition 8.1. **Formal status:** The local calculation and bound attainment are Lean checked. The 19 October working manuscript explicitly states the approach interval; the frozen original retains its unqualified wording.

Let $s=1-t$ and $X(t)=\operatorname{diag}(s,1,1)$. Lean differentiates this actual position path: $\dot X=\operatorname{diag}(-1,0,0)$ and $\ddot X=0$ at every time, including $t=1$. Its skew record is zero. The Gram data are

$$
G=\operatorname{diag}(s^2,1,1),\qquad
H=\operatorname{diag}(-2s,0,0),\qquad
K=\operatorname{diag}(2,0,0).
$$

For $0\leq t<1$, Lean proves that $G$ is positive definite and its actual least eigenvalue is $\mu=s^2$. At $t=1$, $\det X=0$ and the square inverse is unavailable, although the full twice differentiable Jacobi state continues with zero acceleration. The statement $\lambda_{\min}(G)=s^2$ is **local to the approach interval**: for example, at $t=3$ the Gram diagonal is $(4,1,1)$, so its minimum is $1$.

**Working-manuscript correction completed:** the [[PUB03 - Working manuscript 2026-10-19-caustic.pdf|19 October PDF]] states “On the approach interval $0\leq t<1$, its Gram matrix has minimum eigenvalue $(1-t)^2$.” The [[PUB03 - Working PDF and build evidence|build note]] gives its source hash, matched supplement and build receipt. The frozen delivered source remains unchanged and must be read with this explicit interval.

The unperturbed material tide is exactly zero for $t\ne1$. Perturbing only $K$ by $E=\epsilon\operatorname{diag}(1,0,0)$ changes the material matrix by $-E/2$. Converting it through the invertible diagonal position gives

$$
\Delta\mathsf T=\operatorname{diag}\!\left(-\frac{\epsilon}{2s^2},0,0\right).
$$

For $0\leq t<1$ and $\epsilon\geq0$, Lean proves the **operator-norm equality** $\|\Delta\mathsf T\|=\|E\|/(2\mu)=\epsilon/(2s^2)$. Thus this example attains the checked one-channel bound, while the true tidal operator remains zero. The growth is conditioning of the chosen probe arrangement; it is no curvature singularity in this mathematical model. The proof is in `Continuance/TidalReconstruction/CausticExample.lean`, with the final declarations `caustic_least_gram_eigenvalue`, `caustic_physical_tidal_error`, and `caustic_error_norm_eq_bound`.

The supplied `caustic_sensitivity.csv` has **303 model rows**: 101 positive scales from $0.002$ to $1$, each at errors $10^{-8}$, $10^{-6}$ and $10^{-4}$. The source-hashed `tools/check_pub03_caustic_figure.py` checks every row against $\epsilon/(2s^2)$, the CSV and figure hashes against `FIGURE_LEDGER.json`, and the exact frozen formula. The maximum relative difference in the saved floating-point spectral output is $5.05\times10^{-8}$; the saved analytic bound agrees at the recorded floating-point precision. The source PNG was visually inspected: the three legible log-log curves and markers show model calculations, not measured instrument noise. Receipt: `verification/computations/PUB03-caustic-figure.json`.

## Same-shape three-curve figure audit

**Source:** current working PUB03 `paper.tex`, lines 214–243, including the caption for `same_shape_tides`. The [[PUB03 - Equal shapes and tidal focusing proof|exact family and tidal formula]] are Lean checked as Proposition 6.1. [[PUB03 - Reversed rotation proof|The corrected conditional slowing and opposite-rotation clauses]] have separate Lean bindings. The figure is a separate saved calculation.

`tools/check_pub03_same_shape_figure.py` source-hashes the current working caption, the **201-row** CSV, the plotting script and all PDF/SVG/PNG outputs against `FIGURE_LEDGER.json`. For every saved time $t=0,0.025,\ldots,5$, it checks the common length factor $s=1+0.2t$ and each printed trace $2\omega^2/s^4$ for $\omega=0,0.2,0.5$. It also checks the first and last plotted values. The maximum absolute roundoff in the saved values is **0** under the same binary floating-point operations used for this comparison. The source PNG was visually inspected: all three curves, markers, axes and legend are legible and distinguished by line pattern and marker as well as color. Receipt: `verification/computations/PUB03-same-shape-figure.json`. These are calculated Jacobi-model curves, not observations.

## Regular-grid finite-sample illustration

**Source:** Frozen PUB03 `paper.tex`, lines 379–384, Figure `finite_samples` and its caption. **Formal status:** The exact path and sample-time ambiguity are Lean checked; the saved numerical figure is separately audited.

The two specified scale histories are $s_0(t)=1$ and $s_1(t)=1+\frac1{25}\sin^2(\pi t)$. Lean differentiates the second path twice and proves $1\leq s_1(t)\leq26/25$ for every real $t$. Its velocity is $\frac{2\pi}{25}\sin(\pi t)\cos(\pi t)$ and its acceleration is $\frac{2\pi^2}{25}\cos(2\pi t)$. The isotropic position and velocity matrices $X=s_1I_3$ and $\dot X=s_1'I_3$ have $W=0$. The reconstructed tidal trace is therefore

$$
\operatorname{tr}\mathsf T_1(t)=-\frac{6\pi^2}{25}\,
\frac{\cos(2\pi t)}{1+\frac1{25}\sin^2(\pi t)}.
$$

At **every integer** $n$, Lean proves $s_1(n)=s_0(n)=1$ and $s_1'(n)=s_0'(n)=0$, while $\operatorname{tr}\mathsf T_1(n)=-6\pi^2/25\ne0=\operatorname{tr}\mathsf T_0(n)$. This includes all five marked sample times $0,1,2,3,4$ and explains why equal snapshots, even with the same first derivatives, do not determine the tide. The general arbitrary-finite-set claim is separately proved in [[PUB03 - Finite sampling and stability proof|Proposition 9.1's proof]]; this sinusoidal curve is one readable illustration.

`Continuance/TidalReconstruction/RegularGridFigure.lean` contains the exact derivative, skew, trace and integer-sample proofs. The source-hashed `tools/check_pub03_finite_grid_figure.py` checks all **401** saved rows at step $0.01$ against the caption formula, confirms the five marked nodes and half-integer peaks, and matches the CSV, plotting script and PDF/SVG/PNG to `FIGURE_LEDGER.json`. The saved values agree with an independent Python formula evaluation at their stored floating-point precision. [[PUB03 - Working PDF and build evidence|The working manuscript]] contains the source figure; its PNG was inspected and its dashed constant curve, orange ripple and green sample markers are legible. These are calculated model curves, not instrument observations. Receipt: `verification/computations/PUB03-finite-grid-figure.json`.

## Reproduction and bounded literature comparison

**Source:** Frozen PUB03 `paper.tex`, lines 387–394. **Evidence status:** The execution counts and source identities are checked against dated receipts; the three cited prior works support a bounded comparison. Neither a test count nor this reading establishes novelty or independent replication.

| Source statement | Dated evidence and limit |
| --- | --- |
| Thirty dedicated methods in normal and optimized modes | The supplied `audit/execution.json` records both runs on **10 October 2026**, exit 0, with the same 30 named methods, zero failures and unchanged source hashes. Separate `verification/computations/PUB03-opt0.json` and `PUB03-opt1.json` record successful **11 October** reruns against matching source bytes. These are earlier executions, not runs performed by this audit. |
| Fourteen selected inherited methods | `audit/inherited_selected.json` records 14 passing selected Pass05 methods on disposable copies, with before/after hashes equal. It explicitly excludes the rest of Pass05 and external replication. These methods overlap the dedicated scientific themes; the paper does not count them as 44 independent discoveries. |
| 72, 120, 240 and 301 | Both saved dedicated test modes record **72** exact rational states, **120** generalized-spectrum cases, **240** joint-perturbation cases and **301** forward/inverse times. These are finite implementation checks. The 301-time comparison uses separately specified forward and inverse differential equations in one declared runtime. |

`tools/check_pub03_provenance.py` checks the frozen paragraph, saved stdout/stderr digests, mode and method sets, the four counts, inherited before/after source hashes, and the 11 October receipt-to-source hashes. Its current result is `verification/computations/PUB03-provenance-audit.json`. This reconciliation reads prior results; it does not rerun the 30 or 14 methods. The general inverse, trace, stability and bound claims rest on their Lean proof packages rather than these counts.

The manuscript cites three distinct lines of prior work. [Eschenburg and O’Sullivan (1980)](https://opus.bibliothek.uni-augsburg.de/opus4/frontdoor/deliver/index/docId/57844/file/57844.pdf), Section 2, explicitly gives a parallel Jacobi-tensor Wronskian and the Riccati equation. [Cariglia et al. (2018)](https://link.springer.com/article/10.1140/epjc/s10052-018-6133-1), Section 4, use invariant Wronskians to construct conserved quantities and discuss integrability of the Jacobi system. [Puetzfeld and Obukhov (2016)](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.93.044073) describe curvature determination from test-body deviation data; the publisher abstract supports this broad description, while a clause-level comparison to the full methods still needs specialist review. The paper’s complete-positive-Gram-plus-initial-skew inverse is a **specific formulation relative to these cited works**. This three-source audit does not establish that no earlier equivalent inverse exists. The paper appropriately leaves a specialist comparison open before submission.

## Inventory and review

[[PUB03 - Unnumbered assertions inventory|The current working source-line map]] covers the remaining clauses outside the eleven checked numbered results and nine registered supporting claims. A source sentence may restate a proved theorem, but a separate example still needs its own evidence review. The historical frozen-source work candidates below remain as provenance, not as the current status count.

| Frozen PUB03 location | Claim or evidence to review | Current gate |
| --- | --- | --- |
| Lines 37–55 | Physical units, curvature convention and conversion from raw radar ranges to tangent-space separations | Exact input contract mapped above; physical calibration/conversion certificate remains open |
| Line 274 | Free-fall and force calibration | Mathematical gradient ambiguity checked; physical premise still needs external evidence |
| Lines 344–359 | Caustic minimum-eigenvalue wording | Exact local calculation, figure provenance and corrected working edition checked; frozen wording still needs the interval when cited |
| Lines 387–399 | Literature comparison and contribution scope | Three cited sources and computational receipts mapped above; broader prior-art and specialist review pending |

The inventory is a review map, not a completion claim. Independent specialist review, physical measurement validation, and full-page native Obsidian visual inspection remain open.

[[PUB03 - Proof Package|Numbered result map]] · [[Proof standard|Evidence labels]] · [[00 - Proof Packages|All packages]]
