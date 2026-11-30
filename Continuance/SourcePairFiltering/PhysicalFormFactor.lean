import Continuance.SourcePairFiltering.HaarZonalConsequences
import Continuance.SourcePairFiltering.EuclideanSourceIntegrability

/-!
# PUB04: form factors of compact physical sources

The manuscript's measurable, normalized, nonnegative radial densities have
genuine integrable form factors. Consequently the checked physical two-source
response has a strictly positive fixed amplitude in every nonconstant graph
sector at positive pinning depths.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The exact compact-source assumptions imply integrability of the physical
three-dimensional form factor, including the removable value at zero radius. -/
theorem physical_form_factor_integrable
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (hrho : Measurable rho)
    (hnorm : (∫ x : EuclideanThree, rho ‖x‖) = 1)
    (hsupport : ∀ r, support < r → rho r = 0) :
    Integrable (fun x : EuclideanThree =>
      rho ‖x‖ * sphericalFormKernel kappa ‖x‖) volume := by
  apply spherical_form_factor_integrable_of_compact_support
    (volume : Measure EuclideanThree) (fun x => rho ‖x‖) (fun x => ‖x‖)
    kappa support
  · exact hrho.comp continuous_norm.measurable
  · exact continuous_norm.measurable
  · exact spherical_density_integrable_of_normalized rho hnorm
  · exact fun x => norm_nonneg x
  · exact fun x hx => hsupport _ hx

/-- A normalized nonnegative compact physical density has a finite form factor
at least one for every nonnegative screening rate. -/
theorem physical_form_factor_one_le
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (hrho : Measurable rho)
    (hrho_nonnegative : ∀ r, 0 ≤ rho r)
    (hnorm : (∫ x : EuclideanThree, rho ‖x‖) = 1)
    (hsupport : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) :
    1 ≤ spatialFormFactor (volume : Measure EuclideanThree)
      (fun x => rho ‖x‖) (fun x => ‖x‖) kappa := by
  apply spatial_form_factor_one_le_of_compact_support
    (volume : Measure EuclideanThree) (fun x => rho ‖x‖) (fun x => ‖x‖)
    kappa support hk
  · exact hrho.comp continuous_norm.measurable
  · exact continuous_norm.measurable
  · exact fun x => hrho_nonnegative _
  · exact fun x => norm_nonneg x
  · exact spherical_density_integrable_of_normalized rho hnorm
  · exact fun x hx => hsupport _ hx
  · exact hnorm

/-- The fixed physical amplitude is the graph pinning and kinetic factor
times the two genuine spatial form factors. -/
noncomputable def rootPhysicalAmplitude
    (rhoA rhoB : ℝ → ℝ) (mu eta a b : ℝ) (l : Fin 5) : ℝ :=
  rootRadialAmplitude (volume : Measure EuclideanThree)
    (volume : Measure EuclideanThree)
    (fun x => rhoA ‖x‖) (fun x => ‖x‖)
    (fun y => rhoB ‖y‖) (fun y => ‖y‖) mu eta a b l

/-- Positive pinning depths and the manuscript's source hypotheses give a
strictly positive physical amplitude for each nonconstant root sector. -/
theorem root_physical_amplitude_positive
    (rhoA rhoB : ℝ → ℝ) (mu eta a b supportA supportB : ℝ)
    (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0) :
    0 < rootPhysicalAmplitude rhoA rhoB mu eta a b l := by
  have hAf := physical_form_factor_integrable rhoA
    (rootScreeningRate mu eta l) supportA hA hAn hAs
  have hBf := physical_form_factor_integrable rhoB
    (rootScreeningRate mu eta l) supportB hB hBn hBs
  unfold rootPhysicalAmplitude
  exact root_radial_amplitude_positive
    (volume : Measure EuclideanThree) (volume : Measure EuclideanThree)
    (fun x => rhoA ‖x‖) (fun x => ‖x‖)
    (fun y => rhoB ‖y‖) (fun y => ‖y‖)
    mu eta a b l hmu heta ha hb hl
    (fun x => hApos _) (fun y => hBpos _)
    (fun x => norm_nonneg x) (fun y => norm_nonneg y)
    (spherical_density_integrable_of_normalized rhoA hAn)
    (spherical_density_integrable_of_normalized rhoB hBn)
    hAf hBf hAn hBn

/-- The graph-filtered physical response has one positive, distance-independent
amplitude under the source and pinning hypotheses stated in the manuscript. -/
theorem root_physical_signal_positive_amplitude
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R supportA supportB a b : ℝ) (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hR : supportA + supportB < R) :
    0 < rootPhysicalAmplitude rhoA rhoB mu eta a b l ∧
      4 * Real.pi * R *
        rootSectorTraceFilter l
          (rootPinningProfile a *
            rootPhysicalResponseKernel rhoA rhoB mu eta R *
              rootPinningProfile b) =
        rootPhysicalAmplitude rhoA rhoB mu eta a b l *
          Real.exp (-rootScreeningRate mu eta l * R) := by
  constructor
  · exact root_physical_amplitude_positive rhoA rhoB mu eta a b
      supportA supportB l hA hB hAn hBn hAs hBs hApos hBpos
      hmu heta ha hb hl
  · simpa [rootPhysicalAmplitude, rootRadialAmplitude] using
      root_physical_filtered_signal rhoA rhoB mu eta R supportA supportB
        a b l hA hB hAn hBn hAs hBs hmu heta hA0 hB0 hR

/-- Two exterior distances recover the inverse range after removal of the
geometric `1/R` factor, with no form-factor integrability premise left open. -/
theorem root_physical_two_distance_rate
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R₁ R₂ supportA supportB a b : ℝ) (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hAn : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hBn : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hAs : ∀ r, supportA < r → rhoA r = 0)
    (hBs : ∀ r, supportB < r → rhoB r = 0)
    (hApos : ∀ r, 0 ≤ rhoA r) (hBpos : ∀ r, 0 ≤ rhoB r)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hR₁ : supportA + supportB < R₁) (hR₂ : R₁ < R₂) :
    (Real.log (4 * Real.pi * R₁ * rootSectorTraceFilter l
        (rootPinningProfile a *
          rootPhysicalResponseKernel rhoA rhoB mu eta R₁ *
            rootPinningProfile b)) -
      Real.log (4 * Real.pi * R₂ * rootSectorTraceFilter l
        (rootPinningProfile a *
          rootPhysicalResponseKernel rhoA rhoB mu eta R₂ *
            rootPinningProfile b))) /
      (R₂ - R₁) = rootScreeningRate mu eta l := by
  have h₁ := (root_physical_signal_positive_amplitude rhoA rhoB mu eta
    R₁ supportA supportB a b l hA hB hAn hBn hAs hBs hApos hBpos
    hmu heta hA0 hB0 ha hb hl hR₁)
  have h₂ := (root_physical_signal_positive_amplitude rhoA rhoB mu eta
    R₂ supportA supportB a b l hA hB hAn hBn hAs hBs hApos hBpos
    hmu heta hA0 hB0 ha hb hl (lt_trans hR₁ hR₂)).2
  rw [h₁.2, h₂]
  exact finite_source_two_distance_rate h₁.1 hR₂

end Continuance.SourcePairFiltering
