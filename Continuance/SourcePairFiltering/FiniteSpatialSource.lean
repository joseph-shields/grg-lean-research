import Continuance.SourcePairFiltering.FinitePinning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# PUB04 Theorem 6.2: finite spatial-source factors

`AngularYukawa.lean` proves the angular integral separately. This module
checks continuity and compact-support integrability of the source form
factor, its positivity, and the fixed-amplitude inverse-range identity.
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

/-- The removable value at zero makes the hyperbolic source kernel continuous. -/
theorem continuous_spherical_form_kernel (kappa : ℝ) :
    Continuous (sphericalFormKernel kappa) := by
  have hdslope : (fun x : ℝ => if x = 0 then 1 else Real.sinh x / x) =
      dslope Real.sinh 0 := by
    funext x
    simp [dslope, Function.update_apply, slope, Real.deriv_sinh,
      div_eq_inv_mul]
  have hc : Continuous (dslope Real.sinh 0) :=
    continuous_iff_continuousAt.mpr (fun x => by
      by_cases hx : x = 0
      · subst x
        exact continuousAt_dslope_same.mpr
          (Real.hasDerivAt_sinh 0).differentiableAt
      · exact (continuousAt_dslope_of_ne hx).mpr
          Real.continuous_sinh.continuousAt)
  have heq : sphericalFormKernel kappa =
      (fun r => (dslope Real.sinh 0) (kappa * r)) := by
    funext r
    simp only [sphericalFormKernel, ← hdslope]
  rw [heq]
  exact hc.comp (continuous_const.mul continuous_id)

/-- Compact radial support gives a uniform bound on the kernel. -/
theorem spherical_form_kernel_bounded_on_interval
    (kappa support : ℝ) :
    ∃ bound : ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ support →
      ‖sphericalFormKernel kappa r‖ ≤ bound := by
  obtain ⟨bound, hbound⟩ :=
    ((isCompact_Icc.image
      (continuous_spherical_form_kernel kappa)).isBounded).exists_norm_le
  refine ⟨bound, fun r hr hrs => ?_⟩
  exact hbound _ ⟨r, ⟨hr, hrs⟩, rfl⟩

/-- An integrable density with bounded radial support remains integrable
after multiplication by the continuous source form-factor kernel. -/
theorem spherical_form_factor_integrable_of_compact_support
    {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (density radius : α → ℝ)
    (kappa support : ℝ)
    (hdensity : Measurable density)
    (hradius : Measurable radius)
    (hdensity_integrable : MeasureTheory.Integrable density μ)
    (hradius_nonnegative : ∀ x, 0 ≤ radius x)
    (hdensity_support : ∀ x, support < radius x → density x = 0) :
    MeasureTheory.Integrable
      (fun x => density x * sphericalFormKernel kappa (radius x)) μ := by
  obtain ⟨bound, hbound⟩ :=
    spherical_form_kernel_bounded_on_interval kappa support
  have hmeas : Measurable
      (fun x => density x * sphericalFormKernel kappa (radius x)) :=
    hdensity.mul ((continuous_spherical_form_kernel kappa).measurable.comp hradius)
  have hmajorant : MeasureTheory.Integrable
      (fun x => bound * ‖density x‖) μ :=
    hdensity_integrable.norm.const_mul _
  apply MeasureTheory.Integrable.mono' hmajorant hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    by_cases hx : radius x ≤ support
    · calc
        ‖density x * sphericalFormKernel kappa (radius x)‖ =
            ‖density x‖ * ‖sphericalFormKernel kappa (radius x)‖ := by
              rw [norm_mul]
        _ ≤ ‖density x‖ * bound :=
          mul_le_mul_of_nonneg_left (hbound _ (hradius_nonnegative x) hx)
            (norm_nonneg _)
        _ = bound * ‖density x‖ := mul_comm _ _
    · have hs : support < radius x := lt_of_not_ge hx
      simp [hdensity_support x hs])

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

/-- For compactly supported densities, the factor-integrability premise follows
from continuity of the kernel instead of being an extra assumption. -/
theorem spatial_form_factor_one_le_of_compact_support
    {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (density radius : α → ℝ)
    (kappa support : ℝ)
    (hk : 0 ≤ kappa)
    (hdensity : Measurable density) (hradius : Measurable radius)
    (hd : ∀ x, 0 ≤ density x) (hr : ∀ x, 0 ≤ radius x)
    (density_integrable : MeasureTheory.Integrable density μ)
    (hdensity_support : ∀ x, support < radius x → density x = 0)
    (normalized : (∫ x, density x ∂μ) = 1) :
    1 ≤ spatialFormFactor μ density radius kappa := by
  exact spatial_form_factor_one_le μ density radius kappa hk hd hr
    density_integrable
    (spherical_form_factor_integrable_of_compact_support μ density radius
      kappa support hdensity hradius density_integrable hr hdensity_support)
    normalized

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
