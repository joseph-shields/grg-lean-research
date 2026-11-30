import Continuance.SourcePairFiltering.FinitePinning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# PUB04 Theorem 6.2: finite spatial-source factors

The angular Yukawa integral and its two-centre convolution remain
separate obligations. This module checks positivity of the source
form factor and the fixed-amplitude inverse-range identity.
-/

namespace Continuance.SourcePairFiltering

/-- The source's spherical form-factor kernel, including its
continuous value at zero. -/
noncomputable def sphericalFormKernel (kappa radius : ℝ) : ℝ :=
  if kappa * radius = 0 then 1 else
    Real.sinh (kappa * radius) / (kappa * radius)

/-- For nonnegative inverse range and radius, the form-factor
kernel is at least one, hence strictly positive. -/
theorem spherical_form_kernel_one_le
    {kappa radius : ℝ} (hk : 0 ≤ kappa) (hr : 0 ≤ radius) :
    1 ≤ sphericalFormKernel kappa radius := by
  have hp : 0 ≤ kappa * radius := mul_nonneg hk hr
  by_cases hz : kappa * radius = 0
  · simp [sphericalFormKernel, hz]
  · have hpos : 0 < kappa * radius := lt_of_le_of_ne hp (Ne.symm hz)
    have hsinh : kappa * radius ≤ Real.sinh (kappa * radius) :=
      Real.self_le_sinh_iff.mpr hp
    simp only [sphericalFormKernel, hz, ↓reduceIte]
    exact (le_div_iff₀ hpos).2 (by simpa using hsinh)

/-- The zero-range form factor is one at every radius. -/
theorem spherical_form_kernel_zero (radius : ℝ) :
    sphericalFormKernel 0 radius = 1 := by
  simp [sphericalFormKernel]

/-- The radial integral appearing in the source's spatial factor. -/
noncomputable def spatialFormFactor {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (density radius : α → ℝ)
    (kappa : ℝ) : ℝ :=
  ∫ x, density x * sphericalFormKernel kappa (radius x) ∂μ

/-- A normalized nonnegative spatial density gives a form factor
at least one, assuming both displayed integrals exist. -/
theorem spatial_form_factor_one_le
    {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (density radius : α → ℝ)
    (kappa : ℝ)
    (hk : 0 ≤ kappa)
    (hd : ∀ x, 0 ≤ density x) (hr : ∀ x, 0 ≤ radius x)
    (density_integrable : MeasureTheory.Integrable density μ)
    (factor_integrable : MeasureTheory.Integrable
      (fun x => density x * sphericalFormKernel kappa (radius x)) μ)
    (normalized : (∫ x, density x ∂μ) = 1) :
    1 ≤ spatialFormFactor μ density radius kappa := by
  rw [spatialFormFactor, ← normalized]
  exact MeasureTheory.integral_mono density_integrable factor_integrable
    (fun x => by
      have h := spherical_form_kernel_one_le hk (hr x)
      nlinarith [mul_nonneg (hd x) (sub_nonneg.mpr h)])

/-- At zero inverse range the normalized spatial factor is one. -/
theorem spatial_form_factor_zero
    {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (density radius : α → ℝ)
    (normalized : (∫ x, density x ∂μ) = 1) :
    spatialFormFactor μ density radius 0 = 1 := by
  simp [spatialFormFactor, spherical_form_kernel_zero, normalized]

/-- The source amplitude is positive if both finite pinning factors,
the kinetic denominator and both spatial factors are positive. -/
theorem finite_source_amplitude_pos
    {left right denominator formLeft formRight : ℝ}
    (hl : 0 < left) (hr : 0 < right)
    (hd : 0 < denominator)
    (hfl : 0 < formLeft) (hfr : 0 < formRight) :
    0 < left * right / denominator * formLeft * formRight := by
  positivity

/-- Fixed positive amplitude leaves the inverse exponential range
equal to the two-distance logarithmic slope. -/
theorem finite_source_two_distance_rate
    {amplitude kappa radius₁ radius₂ : ℝ}
    (ha : 0 < amplitude) (hr : radius₁ < radius₂) :
    (Real.log (amplitude * Real.exp (-kappa * radius₁)) -
      Real.log (amplitude * Real.exp (-kappa * radius₂))) /
      (radius₂ - radius₁) = kappa := by
  have he₁ := Real.exp_pos (-kappa * radius₁)
  have he₂ := Real.exp_pos (-kappa * radius₂)
  rw [Real.log_mul ha.ne' he₁.ne', Real.log_mul ha.ne' he₂.ne',
    Real.log_exp, Real.log_exp]
  have hne : radius₂ - radius₁ ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  field_simp
  ring

end Continuance.SourcePairFiltering
