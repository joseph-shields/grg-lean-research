# PUB04 — fixed finite-source range preservation

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Theorem 6.2 — Fixed finite-source range preservation|Theorem 6.2]].
**Formal status:** Partial. `Continuance/SourcePairFiltering/FiniteSpatialSource.lean` checks form-factor positivity and exact recovery of a fixed exponential rate. The angular Yukawa identity, its two-centre convolution and the specific finite-pinning factors remain open.

## What the source profile changes

The manuscript assumes fixed normalized nonnegative spherical spatial densities $\rho_A,\rho_B$, each with compact support, and observes the potential outside both supports. Its claimed result has the form

$$F_l(R)=\mathcal A_l e^{-\kappa_lR},\qquad
\mathcal A_l=\frac{h_l(a)h_l(b)}{1+\eta l}
H_{\rho_A}(\kappa_l)H_{\rho_B}(\kappa_l).$$

The spatial factor is $H_\rho(\kappa)=\int\rho(\mathbf r)\,\sinh(\kappa|\mathbf r|)/(\kappa|\mathbf r|)\,d^3r$, with the quotient defined as one when its argument is zero. `sphericalFormKernel` encodes that kernel. For $\kappa,r\geq0$, Lean proves $\sinh(\kappa r)/(\kappa r)\geq1$, including the zero case. `spatial_form_factor_one_le` then proves $H_\rho(\kappa)\geq1$ from nonnegative normalized density and existence of the displayed integrals. `spatial_form_factor_zero` proves $H_\rho(0)=1$.

Under positive finite-pinning factors and kinetic denominator, `finite_source_amplitude_pos` proves $\mathcal A_l>0$. The source factors' positivity for the specified graph is still pending under Proposition 6.1.

## Why a fixed amplitude does not change the range

For any $\mathcal A>0$ and $R_2>R_1$, `finite_source_two_distance_rate` proves exactly

$$\frac{\log(\mathcal A e^{-\kappa R_1})-\log(\mathcal A e^{-\kappa R_2})}{R_2-R_1}=\kappa.$$

The amplitude cancels because the same profile is used at both distances. The manuscript's potential difference must first be multiplied by $R/(\mathcal C D_l)$; taking the slope of the raw $1/R$ potential gives a different expression.

## Remaining bridge to the theorem

The Lean library has not yet proved the manuscript's angular integral identity for the three-dimensional Yukawa kernel. It has not proved that the two non-overlapping spherical density integrals factor into $H_{\rho_A}H_{\rho_B}$, nor connected that exterior convolution to the normalized class-filtered potential for the specified root graph. The result remains partial until those identities and Proposition 6.1's strict spectral factors are established. No spatial measurement or physical source realization is inferred.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
