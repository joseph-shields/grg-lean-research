import Continuance.SourcePairFiltering.GreenTestOuterSupport
import Mathlib.Tactic

/-!
# PUB04: the physical spherical test in the radial weak identity

The actual spherical mean of a compactly supported smooth spatial test
satisfies the analytic profile premises of the checked radial Green boundary
theorem. The angular Laplacian identity is proved in a separate module.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Filter

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The physical spherical test's radial weak Yukawa integrand is
integrable on every positive annulus. -/
theorem green_spherical_weak_intervalIntegrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (kappa a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ)
        (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ))
      (volume : Measure ℝ) a b := by
  have hmean : Continuous (greenSphericalMean φ) := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (green_spherical_mean_hasDerivAt φ r).continuousAt
  have hfirst : Continuous (greenSphericalMeanFirst φ) := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (green_spherical_mean_first_hasDerivAt φ r).continuousAt
  have hsecond := green_spherical_mean_second_continuous φ
  have hy : ContinuousOn (yukawaRadial kappa) (Set.Icc a b) := by
    unfold yukawaRadial
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro r hr
      exact ne_of_gt (lt_of_lt_of_le ha hr.1)
  have hinv : ContinuousOn (fun r : ℝ => (2 : ℝ) / r) (Set.Icc a b) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro r hr
      exact ne_of_gt (lt_of_lt_of_le ha hr.1)
  have hw : ContinuousOn
      (yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ)
        (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ)) (Set.Icc a b) := by
    unfold yukawaRadialWeakIntegrand
    fun_prop
  exact hw.intervalIntegrable_of_Icc hab

/-- The radial weak Yukawa boundary identity applies to the actual sphere
mean of every smooth compactly supported spatial test, with no supplied
profile derivative, support or interval-integrability premise. Its assembly
with the separately checked angular identity into the full three-dimensional
distributional field equation is proved in `GreenMatrixSpatialSource.lean`. -/
theorem green_spherical_mean_radial_weak_delta
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (kappa : ℝ) :
    ∃ b : ℝ, 0 < b ∧
      Tendsto
        (fun a : ℝ => -(∫ r in a..b,
          yukawaRadialWeakIntegrand kappa
            (greenSphericalMean φ)
            (greenSphericalMeanFirst φ)
            (greenSphericalMeanSecond φ) r))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (φ 0)) := by
  obtain ⟨b, hb, houter⟩ := green_spherical_mean_outer_support φ
  refine ⟨b, hb, ?_⟩
  have hlimit := yukawa_radial_weak_integral_tendsto_test_at_zero
    kappa b
    (greenSphericalMean φ)
    (greenSphericalMeanFirst φ)
    (greenSphericalMeanSecond φ)
    hb
    (green_spherical_mean_hasDerivAt φ 0).continuousAt
    (green_spherical_mean_first_continuousAt_zero φ)
    ⟨(houter b le_rfl).1, (houter b le_rfl).2.1⟩
    (fun r _ _ => green_spherical_mean_hasDerivAt φ r)
    (fun r _ _ => green_spherical_mean_first_hasDerivAt φ r)
    (fun a ha hab => green_spherical_weak_intervalIntegrable
      φ kappa a b ha hab)
  simpa only [green_spherical_mean_zero] using hlimit

end Continuance.SourcePairFiltering
