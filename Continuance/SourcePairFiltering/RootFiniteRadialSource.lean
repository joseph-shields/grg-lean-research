import Continuance.SourcePairFiltering.RootGreenBridge
import Continuance.SourcePairFiltering.TwoShellYukawa

/-!
# PUB04 concrete graph response in the radial-polar source model

This combines the checked 240-root pinning factors, an explicit projector
trace filter and the two-source radial-polar Yukawa integral. A separate
three-dimensional spherical-coordinate measure theorem is needed to
identify the manuscript's arbitrary spatial-density convolution with this
radial-polar model.
-/

namespace Continuance.SourcePairFiltering

noncomputable def rootRadialResponseKernel
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (mu eta R : ℝ) : Matrix (Fin 240) (Fin 240) ℝ :=
  spectralKernel rootTableProjector (fun l =>
    twoRadialSourceAverage μA μB densityA radiusA densityB radiusB
      (rootScreeningRate mu eta l) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))

theorem root_radial_filtered_signal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (mu eta R supportA supportB a b : ℝ) (l : Fin 5)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta) (hRpos : 0 < R)
    (hrA : ∀ x, 0 ≤ radiusA x) (hrB : ∀ y, 0 ≤ radiusB y)
    (hboundA : ∀ x, densityA x ≠ 0 → radiusA x ≤ supportA)
    (hboundB : ∀ y, densityB y ≠ 0 → radiusB y ≤ supportB)
    (hexterior : supportA + supportB < R) :
    4 * Real.pi * R *
      rootSectorTraceFilter l
        (rootPinningProfile a *
          rootRadialResponseKernel μA μB densityA radiusA densityB radiusB
            mu eta R * rootPinningProfile b) =
      (rootPinningFactor a l * rootPinningFactor b l /
        (1 + eta * rootLaplacianEigenvalue l) *
          spatialFormFactor μA densityA radiusA
            (rootScreeningRate mu eta l) *
          spatialFormFactor μB densityB radiusB
            (rootScreeningRate mu eta l)) *
        Real.exp (-rootScreeningRate mu eta l * R) := by
  have hkin := root_kinetic_positive eta heta l
  have hkinne : 1 + eta * rootLaplacianEigenvalue l ≠ 0 := ne_of_gt hkin
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hfilter := root_trace_filter_pinning_response a b
    (fun m => twoRadialSourceAverage μA μB densityA radiusA densityB radiusB
      (rootScreeningRate mu eta m) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue m))) l
  change rootSectorTraceFilter l
      (rootPinningProfile a *
        rootRadialResponseKernel μA μB densityA radiusA densityB radiusB mu eta R *
          rootPinningProfile b) =
    rootPinningFactor a l *
      (twoRadialSourceAverage μA μB densityA radiusA densityB radiusB
        (rootScreeningRate mu eta l) R /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))) *
      rootPinningFactor b l at hfilter
  rw [hfilter]
  rw [two_radial_source_factorization μA μB densityA radiusA
    densityB radiusB (rootScreeningRate mu eta l) R
    supportA supportB
    (root_screening_rate_nonnegative mu eta hmu l)
    hrA hrB hboundA hboundB hexterior]
  field_simp [hkinne, hRne, hpine]

noncomputable def rootRadialAmplitude
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (mu eta a b : ℝ) (l : Fin 5) : ℝ :=
  rootPinningFactor a l * rootPinningFactor b l /
    (1 + eta * rootLaplacianEigenvalue l) *
      spatialFormFactor μA densityA radiusA (rootScreeningRate mu eta l) *
      spatialFormFactor μB densityB radiusB (rootScreeningRate mu eta l)

theorem root_radial_amplitude_positive
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (mu eta a b : ℝ) (l : Fin 5)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (ha : 0 < a) (hb : 0 < b) (hl : l ≠ 0)
    (hdA : ∀ x, 0 ≤ densityA x) (hdB : ∀ y, 0 ≤ densityB y)
    (hrA : ∀ x, 0 ≤ radiusA x) (hrB : ∀ y, 0 ≤ radiusB y)
    (hAi : MeasureTheory.Integrable densityA μA)
    (hBi : MeasureTheory.Integrable densityB μB)
    (hAf : MeasureTheory.Integrable
      (fun x => densityA x * sphericalFormKernel
        (rootScreeningRate mu eta l) (radiusA x)) μA)
    (hBf : MeasureTheory.Integrable
      (fun y => densityB y * sphericalFormKernel
        (rootScreeningRate mu eta l) (radiusB y)) μB)
    (hAn : (∫ x, densityA x ∂μA) = 1)
    (hBn : (∫ y, densityB y ∂μB) = 1) :
    0 < rootRadialAmplitude μA μB densityA radiusA densityB radiusB
      mu eta a b l := by
  have hk := root_screening_rate_nonnegative mu eta hmu l
  have hA := spatial_form_factor_one_le μA densityA radiusA
    (rootScreeningRate mu eta l) hk hdA hrA hAi hAf hAn
  have hB := spatial_form_factor_one_le μB densityB radiusB
    (rootScreeningRate mu eta l) hk hdB hrB hBi hBf hBn
  have hpA := (root_pinning_nonzero_factor_bounds a ha l hl).1
  have hpB := (root_pinning_nonzero_factor_bounds b hb l hl).1
  have hkin := root_kinetic_positive eta heta l
  unfold rootRadialAmplitude
  positivity

theorem root_radial_two_distance_rate
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (mu eta a b supportA supportB R₁ R₂ : ℝ) (l : Fin 5)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hRpos : 0 < R₁) (hR : R₁ < R₂)
    (hrA : ∀ x, 0 ≤ radiusA x) (hrB : ∀ y, 0 ≤ radiusB y)
    (hboundA : ∀ x, densityA x ≠ 0 → radiusA x ≤ supportA)
    (hboundB : ∀ y, densityB y ≠ 0 → radiusB y ≤ supportB)
    (hexterior : supportA + supportB < R₁)
    (hamplitude : 0 < rootRadialAmplitude μA μB densityA radiusA
      densityB radiusB mu eta a b l) :
    (Real.log (4 * Real.pi * R₁ * rootSectorTraceFilter l
        (rootPinningProfile a *
          rootRadialResponseKernel μA μB densityA radiusA densityB radiusB
            mu eta R₁ * rootPinningProfile b)) -
      Real.log (4 * Real.pi * R₂ * rootSectorTraceFilter l
        (rootPinningProfile a *
          rootRadialResponseKernel μA μB densityA radiusA densityB radiusB
            mu eta R₂ * rootPinningProfile b))) /
      (R₂ - R₁) = rootScreeningRate mu eta l := by
  have h₁ := root_radial_filtered_signal μA μB densityA radiusA
    densityB radiusB mu eta R₁ supportA supportB a b l hmu heta hRpos
    hrA hrB hboundA hboundB hexterior
  have h₂ := root_radial_filtered_signal μA μB densityA radiusA
    densityB radiusB mu eta R₂ supportA supportB a b l hmu heta
    (lt_trans hRpos hR) hrA hrB hboundA hboundB
    (lt_trans hexterior hR)
  change _ = rootRadialAmplitude μA μB densityA radiusA densityB
      radiusB mu eta a b l * Real.exp (-rootScreeningRate mu eta l * R₁)
    at h₁
  change _ = rootRadialAmplitude μA μB densityA radiusA densityB
      radiusB mu eta a b l * Real.exp (-rootScreeningRate mu eta l * R₂)
    at h₂
  rw [h₁, h₂]
  exact finite_source_two_distance_rate hamplitude hR

end Continuance.SourcePairFiltering
