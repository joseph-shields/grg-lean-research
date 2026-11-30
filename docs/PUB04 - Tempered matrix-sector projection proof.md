# PUB04 — tempered matrix-sector projection

**Status:** The projection and positive-sector uniqueness statements below are **Lean checked for a matrix of tempered distributions satisfying the displayed homogeneous weak equation**. For a same-source competitor whose matrix difference is globally $L^1$, Lean also eliminates the massless zero sector and proves the difference vanishes almost everywhere. Current 0.1g Proposition 2.1 uses a globally continuous decaying same-source competitor, whose bounded tempered projection and massless pointwise proof are checked separately.

[[PUB04 - Spectral Green function proof|Main Green proof]] · [[PUB04 - Compact-test density bridge proof|Compact-test bridge]] · [[PUB04 - Proof Package|PUB04 package]]

## Declared mathematical contract

Let $D=(D_{ij})$ be a $240\times240$ matrix of complex tempered distributions on $\mathbb R^3$. For a complex Schwartz test $\phi$, write $D[\phi]$ for the complex matrix with entries $D_{ij}(\phi)$. Let $L$ be the actual 240-root graph Laplacian, $Z=I+\eta L$, and $P_l$ its five actual spectral projectors. For each real smooth compactly supported test $\psi$, let $\psi_{\mathbb C}$ be its canonical complex inclusion.

The checked reduction assumes the homogeneous weak matrix identity

$$-Z\,D[\Delta\psi_{\mathbb C}]+\mu^2L\,D[\psi_{\mathbb C}]=0
\qquad\text{for every real smooth compactly supported }\psi.$$

This is an **explicit premise**. `root_same_source_weak_difference_zero` now checks the real compact-test integral identity obtained by subtracting the concrete Green source from a same-source competitor $H=G+D$, provided each weak integrand of $D$ is integrable. Identifying that integral identity with the action of a matrix of tempered distributions remains open for arbitrary $D$.

`GreenIntegrableTemperedBridge.lean` supplies a concrete narrower class: if every real matrix entry of $D$ is globally integrable, its complexification lies in $L^1(\mathbb R^3)$ and therefore defines a tempered distribution. Lean constructs the full $240\times240$ matrix and proves each entry acts on every complex Schwartz test by $\int \phi(x)D_{ij}(x)\,dx$. The real compact-test and Laplacian-test instances use the same spatial integrals and the checked identity $\Delta(\psi_{\mathbb C})=(\Delta\psi)_{\mathbb C}$. No smoothness of $D$ is assumed. Global $L^1$ is stronger than the frozen phrase “decay at spatial infinity”.

For this $L^1$ class, Lean also proves the weak integrand is integrable, that finite matrix multiplication commutes with its spatial integral, and that the complex tempered matrix weak action equals the complexification of the real weak integral entry by entry. Thus `root_l1_same_source_weak_matrix_zero` derives the displayed homogeneous matrix equation directly from the same-source point-kernel identity. `root_l1_same_source_positive_projected_zero` then proves **all four positive projected sectors vanish** for $\mu>0$, $\eta\ge0$. `GreenL1HarmonicLiouville.lean` handles the zero sector and obtains full almost-everywhere matrix uniqueness in this class. None of these results shows that unspecified decay implies $L^1$.

## Checked projection

`GreenTemperedMatrixProjection.lean` maps the actual real matrices into complex matrices and proves

$$P_lL=\lambda_lP_l,\qquad
P_lZ=(1+\eta\lambda_l)P_l,\qquad
\sum_{l=0}^4P_l=I.$$

Left multiplication of the weak matrix identity by $P_l$ gives, for every matrix entry,

$$-(1+\eta\lambda_l)\,u_{l,ij}(\Delta\psi_{\mathbb C})
+\mu^2\lambda_l\,u_{l,ij}(\psi_{\mathbb C})=0,$$

where $u_{l,ij}=\sum_k(P_l)_{ik}D_{kj}$ is itself a tempered distribution. The proof uses the exact graph projectors and eigenvalues, not an abstract replacement graph. `root_positive_projected_tempered_zero` applies the already checked real compact-test screened uniqueness theorem to conclude $u_{l,ij}=0$ for every $l\ne0$ and every $i,j$, when $\mu>0$ and $\eta\ge0$.

`root_tempered_matrix_zero_of_zero_mode` then proves that **if** every zero-sector $u_{0,ij}$ also vanishes, projector completeness forces $D=0$. This theorem deliberately leaves zero-sector vanishing as a separate premise.

`root_zero_projected_tempered_harmonic` derives $\Delta u_{0,ij}=0$ from the same matrix weak identity. It uses the checked real-to-complex compact-test bridge to establish the equation on **all** Schwartz tests. `root_zero_projected_frequency_square_zero` equivalently shows the squared-frequency Fourier multiplier annihilates this component. These equations do not imply uniqueness for arbitrary tempered distributions: the multiplier vanishes at frequency zero. The global $L^1$ same-source result supplies the extra regularity used below.

Here is the checked Liouville step. `GreenL1FourierAction.lean` proves every finite projected matrix entry is $L^1$, its constructed tempered distribution equals the **actual** projected tempered entry, and its Fourier transform acts by integration against the projected field's continuous classical Fourier transform $F$. `GreenL1HarmonicLiouville.lean` applies the squared-frequency multiplier equation to show that the continuous product $\lVert\xi\rVert^2 F(\xi)$ has zero pairing with every Schwartz test. Mathlib's fundamental lemma makes this product zero almost everywhere; continuity makes it zero everywhere. Away from $\xi=0$, the squared norm is nonzero, so $F$ vanishes. The singleton $\{0\}$ has measure zero and $F$ is continuous, hence $F$ vanishes there too. Inverse Fourier transform gives the zero tempered distribution. The checked embedding of $L^1$ into tempered distributions then yields $D(x)=0$ for almost every $x$, entry by entry; the finite 240-by-240 matrix conclusion follows. This is `root_l1_same_source_matrix_ae_zero` and `root_l1_admissible_point_source_unique_ae`. Pointwise equality of a chosen kernel representative would require additional regularity.

## Current Proposition 2.1

The current working paper states pointwise uniqueness for a globally continuous, decaying same-source difference. `root_continuous_decaying_admissible_point_source_unique` proves that exact conclusion. The $L^1$ argument on this page supplies a separate almost-everywhere theorem. Neither theorem extends pointwise equality to arbitrary distributional representatives.

[[PUB04 - Spectral Green function proof|Main Green proof]] · [[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
