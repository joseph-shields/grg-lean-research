import Continuance.SourcePairFiltering.GreenScalarWeakBridge
import Mathlib.Tactic

/-!
# PUB04: the full positive-radius scalar weak source integral

The apparent singularity of the radial weak integrand cancels against its
radial weight. Its continuous extension has a finite outer cutoff on the
positive half-line. Continuity of interval primitives identifies the checked
shrinking-annulus boundary limit with the full half-line integral.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory Metric Filter Set
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : E3) 1

theorem green_spherical_mean_radial_weak_delta_at
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa b : ℝ) (hb : 0 < b)
    (houter : greenSphericalMean φ b = 0 ∧ greenSphericalMeanFirst φ b = 0) :
    Tendsto
      (fun a : ℝ => -(∫ r in a..b,
        yukawaRadialWeakIntegrand kappa
          (greenSphericalMean φ)
          (greenSphericalMeanFirst φ)
          (greenSphericalMeanSecond φ) r))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (φ 0)) := by
  have hlimit := yukawa_radial_weak_integral_tendsto_test_at_zero
    kappa b
    (greenSphericalMean φ)
    (greenSphericalMeanFirst φ)
    (greenSphericalMeanSecond φ)
    hb
    (green_spherical_mean_hasDerivAt φ 0).continuousAt
    (green_spherical_mean_first_continuousAt_zero φ)
    houter
    (fun r _ _ => green_spherical_mean_hasDerivAt φ r)
    (fun r _ _ => green_spherical_mean_first_hasDerivAt φ r)
    (fun a ha hab => green_spherical_weak_intervalIntegrable
      φ kappa a b ha hab)
  simpa only [green_spherical_mean_zero] using hlimit


private theorem green_extended_zero_beyond
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa b : ℝ) (hb : 0 < b)
    (houter : ∀ r, b ≤ r →
      greenSphericalMean φ r = 0 ∧
      greenSphericalMeanFirst φ r = 0 ∧
      greenSphericalMeanSecond φ r = 0)
    (r : ℝ) (hr : b ≤ r) :
    greenScalarWeakExtended φ kappa r = 0 := by
  have hp : 0 < r := lt_of_lt_of_le hb hr
  have hz := houter r hr
  rw [greenScalarWeakExtended, green_spherical_mean_laplacian_identity φ r hp,
    hz.1, hz.2.1, hz.2.2]
  ring

private theorem green_extended_integral_Ioi_eq_interval
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa b : ℝ) (hb : 0 < b)
    (houter : ∀ r, b ≤ r →
      greenSphericalMean φ r = 0 ∧
      greenSphericalMeanFirst φ r = 0 ∧
      greenSphericalMeanSecond φ r = 0) :
    (∫ r in Ioi (0 : ℝ), greenScalarWeakExtended φ kappa r) =
      ∫ r in (0 : ℝ)..b, greenScalarWeakExtended φ kappa r := by
  rw [intervalIntegral.integral_of_le hb.le]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro r hr
    exact hr.1
  · intro r hr
    have hbr : b < r := by
      by_contra h
      exact hr.2 ⟨hr.1, le_of_not_gt h⟩
    exact green_extended_zero_beyond φ kappa b hb houter r hbr.le


private theorem green_weak_interval_eq_extended
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b,
      yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ) (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ) r) =
    ∫ r in a..b, greenScalarWeakExtended φ kappa r := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact green_spherical_weak_integrand_eq_extended φ kappa r (lt_trans ha hr.1)

theorem green_spherical_weak_integral_Ioi_eq_source
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) :
    -(∫ r in Ioi (0 : ℝ),
      yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ) (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ) r) = φ 0 := by
  obtain ⟨b, hb, houter⟩ := green_spherical_mean_outer_support φ
  have hboundary := green_spherical_mean_radial_weak_delta_at
    φ kappa b hb ⟨(houter b le_rfl).1, (houter b le_rfl).2.1⟩
  let F := greenScalarWeakExtended φ kappa
  have hcont : Continuous F := green_scalar_weak_extended_continuous φ kappa
  have hprimitive : Continuous (fun a : ℝ => -(∫ r in a..b, F r)) := by
    have h := intervalIntegral.continuous_primitive
      (fun a c => hcont.intervalIntegrable (μ := (volume : Measure ℝ)) a c) b
    convert h using 1
    funext a
    rw [intervalIntegral.integral_symm b a]
    ring
  have hlimitF : Tendsto (fun a : ℝ => -(∫ r in a..b, F r))
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (-(∫ r in (0 : ℝ)..b, F r))) :=
    hprimitive.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hiio : Iio b ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hb)
  have hevent : (fun a : ℝ => -(∫ r in a..b,
        yukawaRadialWeakIntegrand kappa
          (greenSphericalMean φ) (greenSphericalMeanFirst φ)
          (greenSphericalMeanSecond φ) r)) =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)]
      (fun a : ℝ => -(∫ r in a..b, F r)) := by
    filter_upwards [self_mem_nhdsWithin, hiio] with a ha hab
    exact congrArg Neg.neg (green_weak_interval_eq_extended φ kappa a b ha hab.le)
  have hboundaryF : Tendsto (fun a : ℝ => -(∫ r in a..b, F r))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (φ 0)) :=
    hboundary.congr' hevent
  have hvalue : -(∫ r in (0 : ℝ)..b, F r) = φ 0 :=
    tendsto_nhds_unique hlimitF hboundaryF
  have hhalf := green_extended_integral_Ioi_eq_interval φ kappa b hb houter
  have hweak : (∫ r in Ioi (0 : ℝ),
      yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ) (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ) r) =
      ∫ r in Ioi (0 : ℝ), F r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact green_spherical_weak_integrand_eq_extended φ kappa r hr
  rw [hweak, hhalf]
  exact hvalue
end Continuance.SourcePairFiltering
