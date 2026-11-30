import Continuance.SourcePairFiltering.EuclideanRotation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Integrability of the exterior physical Yukawa source

A measurable, integrable spherical density supported in a finite ball remains
integrable against the Yukawa kernel at an observation strictly outside that
ball. A bounded-density version is also proved. This excludes the kernel
singularity and makes the spatial convolution a genuine Bochner integral.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

theorem exterior_yukawa_distance_lower
    {support : ℝ} {observation source : EuclideanThree}
    (hsource : ‖source‖ ≤ support) (hexterior : support < ‖observation‖) :
    0 < ‖observation‖ - support ∧
      ‖observation‖ - support ≤ ‖observation - source‖ := by
  constructor
  · linarith
  · have h := norm_sub_norm_le observation source
    linarith

theorem exterior_yukawa_kernel_bound
    {kappa support : ℝ} {observation source : EuclideanThree}
    (hk : 0 ≤ kappa) (hsource : ‖source‖ ≤ support)
    (hexterior : support < ‖observation‖) :
    0 ≤ euclideanYukawaKernel kappa observation source ∧
      euclideanYukawaKernel kappa observation source ≤
        1 / (‖observation‖ - support) := by
  obtain ⟨hgap, hdist⟩ :=
    exterior_yukawa_distance_lower hsource hexterior
  have hdistpos : 0 < ‖observation - source‖ :=
    lt_of_lt_of_le hgap hdist
  have hexp : Real.exp (-kappa * ‖observation - source‖) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hk (norm_nonneg (observation - source))]
  have hexp0 : 0 ≤ Real.exp (-kappa * ‖observation - source‖) :=
    (Real.exp_pos _).le
  unfold euclideanYukawaKernel
  constructor
  · exact div_nonneg hexp0 hdistpos.le
  · apply (div_le_div_iff₀ hdistpos hgap).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hexp) hgap.le]

/-- The actual three-dimensional source integral exists for a measurable,
uniformly bounded radial density with finite support and an exterior
observation, at nonnegative inverse range. -/
theorem spherical_density_convolution_integrable
    (rho : ℝ → ℝ) (kappa support bound : ℝ)
    (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_bound : ∀ r, |rho r| ≤ bound)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    Integrable (fun source : EuclideanThree =>
      rho ‖source‖ * euclideanYukawaKernel kappa observation source)
        volume := by
  let region : Set EuclideanThree := closedBall 0 support
  let integrand : EuclideanThree → ℝ := fun source =>
    rho ‖source‖ * euclideanYukawaKernel kappa observation source
  have hmeas : Measurable integrand := by
    unfold integrand euclideanYukawaKernel
    fun_prop
  have hbound0 : 0 ≤ bound :=
    le_trans (abs_nonneg (rho 0)) (hrho_bound 0)
  have hgap : 0 < ‖observation‖ - support := sub_pos.mpr hexterior
  have hpoint (source : EuclideanThree) (hs : source ∈ region) :
      ‖integrand source‖ ≤ bound / (‖observation‖ - support) := by
    have hs' : ‖source‖ ≤ support := by
      simpa [region, mem_closedBall, dist_zero_left] using hs
    obtain ⟨hkn, hkb⟩ := exterior_yukawa_kernel_bound hk hs' hexterior
    have hρ := hrho_bound ‖source‖
    have hρ' : ‖rho ‖source‖‖ ≤ bound := by simpa [Real.norm_eq_abs] using hρ
    calc
      ‖integrand source‖ = ‖rho ‖source‖‖ *
          euclideanYukawaKernel kappa observation source := by
            simp [integrand, norm_mul, Real.norm_eq_abs, abs_of_nonneg hkn]
      _ ≤ bound * euclideanYukawaKernel kappa observation source :=
        mul_le_mul_of_nonneg_right hρ' hkn
      _ ≤ bound * (1 / (‖observation‖ - support)) :=
        mul_le_mul_of_nonneg_left hkb hbound0
      _ = bound / (‖observation‖ - support) := by ring
  have hfinite : volume region ≠ ⊤ := by
    dsimp [region]
    exact measure_closedBall_lt_top.ne
  have hwithin : IntegrableOn integrand region volume := by
    apply Measure.integrableOn_of_bounded hfinite hmeas.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_closedBall).2
    exact Filter.Eventually.of_forall (fun source hs => hpoint source hs)
  have hsupport : Function.support integrand ⊆ region := by
    intro source hnonzero
    by_contra hs
    have hs' : support < ‖source‖ := by
      simpa [region, mem_closedBall, dist_zero_left] using hs
    exact hnonzero (by simp [integrand, hrho_support _ hs'])
  exact (integrableOn_iff_integrable_of_support_subset hsupport).1 hwithin

/-- The source theorem needs only an integrable compactly supported density:
exterior separation uniformly bounds the Yukawa multiplier on its support. -/
theorem spherical_density_convolution_integrable_of_integrable
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_integrable : Integrable
      (fun source : EuclideanThree => rho ‖source‖) volume)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    Integrable (fun source : EuclideanThree =>
      rho ‖source‖ * euclideanYukawaKernel kappa observation source)
        volume := by
  let gap := ‖observation‖ - support
  have hgap : 0 < gap := sub_pos.mpr hexterior
  have hmeas : Measurable (fun source : EuclideanThree =>
      rho ‖source‖ * euclideanYukawaKernel kappa observation source) := by
    unfold euclideanYukawaKernel
    fun_prop
  have hmajorant : Integrable (fun source : EuclideanThree =>
      (1 / gap) * ‖rho ‖source‖‖) volume :=
    hrho_integrable.norm.const_mul _
  apply Integrable.mono' hmajorant hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun source => by
    by_cases hs : ‖source‖ ≤ support
    · obtain ⟨hkn, hkb⟩ := exterior_yukawa_kernel_bound hk hs hexterior
      calc
        ‖rho ‖source‖ * euclideanYukawaKernel kappa observation source‖ =
            ‖rho ‖source‖‖ * euclideanYukawaKernel kappa observation source := by
              simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hkn]
        _ ≤ ‖rho ‖source‖‖ * (1 / gap) :=
          mul_le_mul_of_nonneg_left hkb (norm_nonneg _)
        _ = (1 / gap) * ‖rho ‖source‖‖ := by ring
    · have hs' : support < ‖source‖ := lt_of_not_ge hs
      simp [hrho_support _ hs'])

/-- A unit-normalized spatial density has a genuine integrable total mass:
the Bochner integral of a nonintegrable function is zero. -/
theorem spherical_density_integrable_of_normalized
    (rho : ℝ → ℝ)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1) :
    Integrable (fun source : EuclideanThree => rho ‖source‖) volume := by
  by_contra hnot
  have hzero := integral_undef hnot
  rw [hzero] at hrho_normalized
  norm_num at hrho_normalized

/-- Under the manuscript's unit-normalization premise, the exterior physical
convolution is integrable without a separate integrability assumption. -/
theorem spherical_density_convolution_integrable_of_normalized
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    Integrable (fun source : EuclideanThree =>
      rho ‖source‖ * euclideanYukawaKernel kappa observation source)
        volume :=
  spherical_density_convolution_integrable_of_integrable rho kappa support
    observation hrho (spherical_density_integrable_of_normalized rho hrho_normalized)
    hrho_support hk hexterior

/-- For a normalized nonnegative spherical density, the physical exterior
convolution is finite, nonnegative and bounded by the inverse gap to the
source support. -/
theorem spherical_density_convolution_exterior_bound
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_integrable : Integrable
      (fun source : EuclideanThree => rho ‖source‖) volume)
    (hrho_nonnegative : ∀ r, 0 ≤ rho r)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    0 ≤ sphericalDensityConvolution rho kappa observation ∧
      sphericalDensityConvolution rho kappa observation ≤
        1 / (‖observation‖ - support) := by
  let gap := ‖observation‖ - support
  have hconv := spherical_density_convolution_integrable_of_integrable
    rho kappa support observation hrho hrho_integrable hrho_support hk hexterior
  have hmajorant : Integrable (fun source : EuclideanThree =>
      (1 / gap) * rho ‖source‖) volume :=
    hrho_integrable.const_mul _
  have hpoint (source : EuclideanThree) :
      0 ≤ rho ‖source‖ * euclideanYukawaKernel kappa observation source ∧
        rho ‖source‖ * euclideanYukawaKernel kappa observation source ≤
          (1 / gap) * rho ‖source‖ := by
    by_cases hs : ‖source‖ ≤ support
    · obtain ⟨hkn, hkb⟩ := exterior_yukawa_kernel_bound hk hs hexterior
      constructor
      · exact mul_nonneg (hrho_nonnegative _) hkn
      · calc
          rho ‖source‖ * euclideanYukawaKernel kappa observation source ≤
              rho ‖source‖ * (1 / gap) :=
            mul_le_mul_of_nonneg_left (by simpa [gap] using hkb)
              (hrho_nonnegative _)
          _ = (1 / gap) * rho ‖source‖ := by ring
    · have hs' : support < ‖source‖ := lt_of_not_ge hs
      simp [hrho_support _ hs']
  constructor
  · unfold sphericalDensityConvolution
    exact integral_nonneg (fun source => (hpoint source).1)
  · unfold sphericalDensityConvolution
    have hbound := integral_mono hconv hmajorant (fun source => (hpoint source).2)
    rw [integral_const_mul, hrho_normalized, mul_one] at hbound
    exact hbound

/-- The paper's normalized nonnegative compact-source hypotheses imply the
same explicit inverse-gap bound, with spatial integrability derived above. -/
theorem spherical_density_convolution_exterior_bound_of_normalized
    (rho : ℝ → ℝ) (kappa support : ℝ)
    (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_nonnegative : ∀ r, 0 ≤ rho r)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    0 ≤ sphericalDensityConvolution rho kappa observation ∧
      sphericalDensityConvolution rho kappa observation ≤
        1 / (‖observation‖ - support) :=
  spherical_density_convolution_exterior_bound rho kappa support observation
    hrho (spherical_density_integrable_of_normalized rho hrho_normalized)
    hrho_nonnegative hrho_normalized hrho_support hk hexterior

end Continuance.SourcePairFiltering
