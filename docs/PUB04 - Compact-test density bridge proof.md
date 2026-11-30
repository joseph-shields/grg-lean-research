# PUB04 — compact tests and the remaining Green uniqueness bridge

**Status:** The compact cutoff, $O(R^{-1})$ error in every Schwartz seminorm, full Schwartz-topology convergence, and transfer from real smooth compact tests to all complex Schwartz tests are **Lean checked** for complex-linear continuous functionals. The four positive root sectors are unique from the corresponding real-test homogeneous weak premise for an already tempered scalar sector. The global $L^1$ same-source competitor class now supplies the matrix premise and has a separate checked massless-sector proof. The current 0.1g proposition uses a globally continuous decaying same-source competitor; its bounded tempered bridge and zero-sector proof are checked separately. Arbitrary competitors remain outside this statement.

**Where this fits:** [[PUB04 - Spectral Green function proof|The main Green proof]] establishes the concrete point-source identity on real compactly supported smooth tests. `root_screened_real_compact_test_weak_unique` now proves uniqueness of each positive root sector from its homogeneous weak identity on that same real test class, canonically included in complex Schwartz space. The remaining connection concerns an arbitrary competitor's distribution and its actual matrix-to-sector projection.

## Two spaces of tests

Write $C_c^\infty(\mathbb R^3)$ for smooth compactly supported tests and $\mathcal S(\mathbb R^3)$ for Schwartz tests, whose derivatives decay faster than every power of distance. Every compactly supported smooth test is Schwartz. The reverse inclusion fails: a Gaussian is Schwartz and has no compact support. Therefore the point-source identity on $C_c^\infty$ cannot simply be substituted into a theorem stated for all of $\mathcal S$.

For a tempered distribution $u\in\mathcal S'$ and positive coefficients $a,c$, define the continuous linear functional

$$v(\phi)=-c\,u(\Delta\phi)+a\,u(\phi),\qquad \phi\in\mathcal S(\mathbb R^3).$$

Lean now proves $v=0$ from vanishing on complex compactly supported Schwartz tests, and then $u=0$. It remains to derive that compact-test premise from an arbitrary competitor's point-source identity.

## Written density proof

Choose a smooth cutoff $\chi:\mathbb R^3\to[0,1]$ that equals one on $|x|\le1$ and zero on $|x|\ge2$. For $R\ge1$, put $\chi_R(x)=\chi(x/R)$ and $\phi_R=\chi_R\phi$. Then $\phi_R\in C_c^\infty$ for every Schwartz $\phi$.

For multiindices $\alpha,\beta$, use the defining Schwartz seminorms

$$p_{\alpha,\beta}(f)=\sup_x |x^\alpha\partial^\beta f(x)|.$$

The error is $(1-\chi_R)\phi$. Leibniz's rule gives

$$\partial^\beta[(1-\chi_R)\phi]
=(1-\chi_R)\partial^\beta\phi
-\sum_{0<\gamma\le\beta}{\beta\choose\gamma}
R^{-|\gamma|}(\partial^\gamma\chi)(x/R)
\partial^{\beta-\gamma}\phi.$$

The first term vanishes for $|x|\le R$. On its remaining support, $|x|\ge R$, so

$$|x^\alpha(1-\chi_R)\partial^\beta\phi(x)|
\le R^{-1}|x|^{|\alpha|+1}|\partial^\beta\phi(x)|.$$

Each term in the sum is supported where $R\le|x|\le2R$. If $M_\gamma=\sup_y|\partial^\gamma\chi(y)|<\infty$, it is bounded by

$$M_\gamma R^{-|\gamma|-1}
|x|^{|\alpha|+1}|\partial^{\beta-\gamma}\phi(x)|.$$

The right-hand factors have finite suprema because $\phi$ is Schwartz. The sum has finitely many terms. Thus $p_{\alpha,\beta}(\phi-\phi_R)\to0$ as $R\to\infty$ for every $\alpha,\beta$. This is convergence in the Schwartz topology. Continuity of $v$ then gives

$$v(\phi)=\lim_{R\to\infty}v(\phi_R)=0.$$

This density and continuity step is now also Lean checked using Mathlib's weighted iterated Fréchet-derivative seminorms, which generate its Schwartz topology.

## Checked cutoff component

`GreenSchwartzCutoff.lean` constructs `cutoffBump R` for every $R>0$. Lean proves it is smooth and compactly supported, equals one for $|x|\le R$, and vanishes for $|x|\ge2R$. `cutoffSchwartz R φ` is a compactly supported Schwartz test with those same inner and outer properties. The theorem `cutoffBump_scale` expresses every radius as a scaling of the fixed unit bump. For every derivative order $n$, `cutoff_derivative_bound` proves the uniform estimate

$$\sup_x\lVert D^n\chi_R(x)\rVert\le C_nR^{-n}$$

with one finite constant $C_n$ independent of $R$ and $x$. The proof bounds each derivative of the fixed compact bump and uses Mathlib's iterated derivative scaling theorem.

For Mathlib's weighted iterated Fréchet-derivative seminorm $p_{k,n}$, `cutoff_seminorm_zero_bound` now checks the exact estimate

$$p_{k,0}(\chi_R\phi-\phi)\le R^{-1}p_{k+1,0}(\phi),\qquad R>0.$$

The check uses the identity on $|x|\le R$, the bound $|\chi_R-1|\le1$, and one extra Schwartz weight outside. For every $n$, `cutoff_error_derivative_inner_zero` proves $D^n(\chi_R\phi-\phi)(x)=0$ when $|x|<R$. `cutoff_product_derivative_bound` checks the finite Leibniz estimate for $D^n(\chi_R\phi)$, while `cutoff_error_derivative_le` adds the norm of $D^n\phi$ to bound the error.

`cutoff_seminorm_all_bound` now combines those lemmas: for each $k,n$ and Schwartz $\phi$, there is a finite constant $M_{k,n,\phi}\ge0$, independent of $R$, such that

$$p_{k,n}(\chi_R\phi-\phi)\le M_{k,n,\phi}R^{-1},\qquad R\ge1.$$

The proof uses one extra Schwartz weight $p_{k+1,n-i}(\phi)$ for each term in the finite product sum and the inequality $R|x|^k\le|x|^{k+1}$ outside the cutoff ball. `cutoff_seminorm_all_tendsto` proves every seminorm tends to zero along $R=N+1$; `cutoff_schwartz_tendsto` invokes Mathlib's seminorm characterization of the Schwartz topology. `continuous_zero_of_compact_schwartz_tests` then proves any continuous functional vanishing on all compactly supported Schwartz tests vanishes on all Schwartz tests. `root_screened_compact_schwartz_weak_unique` applies this transfer to the four positive root sectors.

## Real tests and complex Fourier tests

The point-source proof uses a real smooth compact `TestFunction`; Mathlib's tempered Fourier theorem uses complex Schwartz tests. `GreenRealComplexTestBridge.lean` closes this test-class change for a **given complex-linear continuous functional**. Its `complexifySchwartz` maps a real Schwartz test into the complex space, and `realTestToSchwartz` regards each real smooth compact test as Schwartz. Conversely, a compact real Schwartz test packages as the same smooth compact `TestFunction`.

Every complex Schwartz test decomposes pointwise and in the Schwartz space as

$$\phi=\operatorname{Re}\phi+i\operatorname{Im}\phi.$$

The real and imaginary parts retain compact support. Thus a complex-linear functional that vanishes on the complexifications of all real smooth compact tests vanishes on all compact complex Schwartz tests. Cutoff density then makes it vanish on all complex Schwartz tests. Lean checks this in `continuous_linear_zero_of_real_smooth_compact_test`. `root_screened_real_compact_test_weak_unique` packages the exact positive-sector consequence for a tempered scalar sector and the paper's real smooth compact test type. It **assumes** that sector's homogeneous weak identity on those tests; it does not derive it from an arbitrary competing matrix kernel.

[[PUB04 - Tempered matrix-sector projection proof|The matrix-sector proof]] constructs these positive scalar sectors from a **matrix of tempered distributions already satisfying the homogeneous real-test matrix weak equation**. The globally $L^1$ same-source class now supplies that matrix and equation and yields almost-everywhere uniqueness. The remaining question concerns competitors under the frozen paper's undefined decay phrase.

## Exact Lean obligations

1. **Lean checked:** construct the cutoff and prove its support, values, scaled derivative bounds, all weighted seminorm estimates and full Schwartz-topology convergence in `GreenSchwartzCutoff.lean`.
2. **Lean checked:** a continuous functional zero on all complex compactly supported Schwartz tests is zero on all Schwartz tests; each positive root sector is unique under that compact-test homogeneous weak premise.
3. **Lean checked:** a complex-linear continuous functional zero on all canonically complexified real smooth compact tests is zero on all complex Schwartz tests; each positive tempered root sector is unique under its corresponding real-test homogeneous weak premise.
4. **Checked for global $L^1$ differences; open for the frozen generality:** this class makes the difference a tempered distribution, permits subtraction of the concrete same-source real matrix identities, and yields each actual projected scalar weak premise. The frozen paper does not define the needed class.
5. **Checked for global $L^1$ differences:** `GreenL1HarmonicLiouville.lean` uses the continuous classical Fourier transform to eliminate the massless zero sector, then proves the original matrix difference vanishes almost everywhere. The positive screened theorem alone does not cover this mode.

The frozen proposition says only “with decay at spatial infinity.” It does not define the arbitrary competitor class needed in steps 4–5. The tracked working edition explicitly uses a globally $C^2$ decaying difference; its uniqueness is already Lean checked. Neither the written density proof nor the positive-sector theorem silently upgrades the frozen wording.

[[PUB04 - Proof Package|PUB04 package]] · [[PUB04 - Spectral Green function proof|Full Green proof]] · [[Proof standard|Evidence labels]]
