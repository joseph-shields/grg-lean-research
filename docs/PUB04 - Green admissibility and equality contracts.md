# PUB04 — Green admissibility and equality

**Purpose:** State the checked contracts for current authoritative Proposition 2.1 and the separate integrable-kernel result. The displayed Green formula and source equation use the actual 240-root graph, $\mu>0$, and $\eta\geq0$.

[[PUB04 - Spectral Green function proof|Green proof]] · [[PUB04 - Tempered matrix-sector projection proof|Sector proof]] · [[PUB04 - Weak harmonic decay proof map|Decay proof map]] · [[PUB04 - Proof Package|PUB04 package]]

## Current Proposition 2.1

Working edition 0.1g, `sources/PUB04/source/paper.tex` lines 70–79, is authoritative. Its TeX SHA-256 is `242338804c9928e2dd15d3d1d888f992042ae2791b030bccc105820ed1293e48`. It asserts the displayed distributional point Green matrix and its decay, then pointwise uniqueness only when a competing same-source kernel differs by a globally continuous real matrix field tending to zero at infinity. `root_green_matrix_spatial_distributional_source` checks the point-source identity; `root_continuous_decaying_admissible_point_source_unique` checks pointwise zero of the difference. The following paragraph states a **separate** global $L^1$ same-source theorem and concludes equality almost everywhere; `root_l1_admissible_point_source_unique_ae` checks it.

A matrix field altered at one non-source point has the same distributional source and decay but differs there. Lean checks this representative counterexample through `point_spike_matrix_ae_zero`, `point_spike_matrix_weak_zero` and `point_spike_matrix_nonzero_at`. Thus the continuity premise is needed for the stated pointwise conclusion. Arbitrary distributional competitors are outside current Proposition 2.1.

## Statements with different scope

| Edition or class | Competing kernel | Equality proved | Evidence |
| --- | --- | --- | --- |
| Preserved working 0.1e proposition, global $C^2$ class | $H=G+D$ has the same distributional point source; $D$ extends to a globally $C^2$ real $240\times240$ matrix field and tends to zero at infinity. | $D(x)=0$ at **every** spatial point. Thus the chosen kernels agree pointwise away from the source. | `root_admissible_point_source_unique` in `GreenPointSourceCompetitor.lean`; preserved 0.1e TeX, Markdown and PDF. |
| Current working 0.1g proposition, continuous decaying difference | $H=G+D$ has the same point-source identity on every real smooth compact test; $D$ is globally continuous and tends to zero at infinity. No $C^2$ or global $L^1$ condition is imposed. | $D(x)=0$ at **every** spatial point. | `root_continuous_decaying_admissible_point_source_unique` in `GreenContinuousDecayUniqueness.lean`; current TeX, Obsidian Markdown and PDF; [[PUB04 - Weak harmonic decay proof map]]. |
| Additional global $L^1$ class | $H=G+D$ has the same point-source identity on every real smooth compactly supported test; every complexified real entry $D_{ij}$ is integrable on $\mathbb R^3$. No smoothness is required. | $D=0$ **almost everywhere** as a matrix, equivalently $H=G$ as distributions and almost everywhere as locally integrable kernels. | `root_l1_admissible_point_source_unique_ae` in `GreenL1HarmonicLiouville.lean`. |
| Continuous global $L^1$ representative | The preceding global $L^1$ same-source hypotheses hold, and the matrix difference $D$ is continuous on all of $\mathbb R^3$. | $D(x)=0$ at **every** point. This uses continuity and almost-everywhere uniqueness; it does not require two spatial derivatives. | `root_l1_continuous_same_source_matrix_zero` and `root_l1_continuous_admissible_point_source_unique` in `GreenL1HarmonicLiouville.lean`. |
| Continuous away from the source | The global $L^1$ same-source hypotheses hold, and $D$ is continuous on $\mathbb R^3\setminus\{0\}$. | $D(x)=0$ for every $x\ne0$. Its value at the source is unrestricted by this contract. | `root_l1_off_source_continuous_unique` in `GreenL1HarmonicLiouville.lean`. |

The current continuous-decay theorem strengthens the preserved 0.1e $C^2$ pointwise theorem under the same global decay and same-source premises. The $L^1$ theorem is a separate sufficient contract with an almost-everywhere conclusion. Continuity upgrades that $L^1$ conclusion to pointwise equality on the region where continuity holds. In particular, continuity away from the point source fixes the physically sampled kernel at every non-source point. Decay to zero does not state global $L^1$ integrability, and global $L^1$ alone does not select a pointwise representative or guarantee a pointwise limit at infinity.

## Why the equality word matters

A field can be changed at one spatial point without changing its distribution. For any nonzero real matrix $A$ and point $x_0$, set $D(x)=A$ when $x=x_0$ and $D(x)=0$ otherwise. Then $D$ is zero almost everywhere, every Schwartz pairing of $D$ is zero, and $D(x_0)\ne0$. Lean checks these three facts in `point_spike_matrix_ae_zero`, `point_spike_matrix_weak_zero`, and `point_spike_matrix_nonzero_at`. A distributional point-source equation therefore determines an $L^1$ difference only up to almost-everywhere equality. A pointwise assertion needs a representative condition such as the current working proposition's global continuity hypothesis.

## Checked route for the $L^1$ class

1. `root_same_source_weak_difference_zero` subtracts the concrete Green identity from the competitor identity on real compact tests.
2. `root_l1_same_source_weak_matrix_zero` makes that identity the homogeneous weak equation of the actual tempered $240\times240$ difference.
3. `root_l1_same_source_positive_projected_zero` eliminates the four positive graph sectors.
4. `root_l1_same_source_zero_projected_zero` eliminates the massless sector. The projected $L^1$ field has a continuous classical Fourier transform; the squared-frequency equation makes its product with $\lVert\xi\rVert^2$ zero as a distribution, then everywhere by the fundamental lemma and continuity. The origin is a null singleton, so continuity and Fourier inversion finish the step.
5. Projector completeness gives the zero tempered matrix. Injectivity of the $L^1$ embedding yields `root_l1_same_source_matrix_ae_zero` and the competing-kernel conclusion.

No simulation is used as a substitute for any of these analytic steps. The finite computational checks elsewhere in PUB04 address the discrete graph and preparation model.

## What local integrability already gives

The point-source identity tests the kernel only against smooth functions with compact spatial support. Lean now proves in `pointWeakIntegrand_locally_integrable` that each such weak integrand is integrable when every real matrix entry of $D$ is merely **locally integrable**. The finite matrix coefficients preserve local integrability, while the test function and its Laplacian confine each product to a compact set. `root_local_same_source_weak_difference_zero` then subtracts the concrete point-source identity and obtains the exact homogeneous weak equation without global $L^1$, continuity, or differentiability assumptions.

Local integrability alone does **not** prove uniqueness for the larger class. Decay alone does not imply global $L^1$: $f(x)=1/(1+\lVert x\rVert)$ tends to zero on $\mathbb R^3$, while its polar integral $4\pi\int_0^\infty r^2/(1+r)\,dr$ diverges. The continuous-decay subclass has since been discharged by the checked mollifier and maximum-principle proof below. Merely locally integrable competitors remain outside that theorem.

For the broader **entrywise $L^\infty$ class**, `GreenBoundedTemperedBridge.lean` constructs the actual $240\times240$ tempered matrix and identifies every Schwartz, real compact-test, and Laplacian-test action with the original spatial integral. Its local integrability is derived from $L^\infty$ membership. The same-source weak identity then eliminates all four **positive** graph sectors and proves that the **zero** sector is a harmonic tempered distribution whose squared-frequency Fourier multiplier vanishes. Global continuity and decay imply this entrywise $L^\infty$ premise. For that continuous-decay subclass, the [[PUB04 - Weak harmonic decay proof map|weak-to-classical proof]] smooths the actual zero-projected entry, transfers its weak harmonic identity to every exact normalized convolution, preserves spatial decay, and applies the maximum principle. Continuity then upgrades the four positive-sector distributional zeros to pointwise zeros. Projector completeness yields the full pointwise theorem `root_continuous_decaying_admissible_point_source_unique`. This proof does not assert pointwise equality for an arbitrary merely $L^\infty$ representative.

## Source correspondence

The current 0.1g Proposition 2.1 is the active source statement in `claim-registry.json` and `verification/statement-bindings.json`; its continuous-decay pointwise theorem is Lean checked. The separate global $L^1$ almost-everywhere paragraph is also checked. These are the two conclusions used by this proof package.

[[PUB04 - Spectral Green function proof|Green proof]] · [[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
