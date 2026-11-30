import Continuance.SourcePairFiltering.RadialGreenBoundary
import Continuance.SourcePairFiltering.SphereHaarNormalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# PUB04: spherical averages of spatial test functions

The normalized Haar-sphere average preserves a spatial test's value at the
source. Differentiation of this average and the full distributional Green
equation are separate obligations.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Filter

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The physical spherical mean, with the same Haar measure and `4π`
normalization as the checked three-dimensional polar decomposition. -/
noncomputable def greenSphericalMean (φ : EuclideanThree → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ n : sphere (0 : EuclideanThree) 1,
      φ (r • n.1) ∂(volume : Measure EuclideanThree).toSphere

/-- The normalized spherical mean has exactly the test value at radius zero. -/
theorem green_spherical_mean_zero (φ : EuclideanThree → ℝ) :
    greenSphericalMean φ 0 = φ 0 := by
  rw [greenSphericalMean]
  simp only [zero_smul, integral_const]
  rw [euclidean_three_toSphere_total]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- For a bounded continuous spatial test, its spherical mean tends to its
value at the source. Compactly supported smooth tests satisfy these premises. -/
theorem green_spherical_mean_tendsto_zero
    (φ : EuclideanThree → ℝ) (hφ : Continuous φ)
    (hbounded : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (greenSphericalMean φ) (nhds (0 : ℝ)) (nhds (φ 0)) := by
  obtain ⟨C, hC⟩ := hbounded
  have hmean : Tendsto
      (fun r : ℝ => ∫ n : sphere (0 : EuclideanThree) 1,
        φ (r • n.1) ∂(volume : Measure EuclideanThree).toSphere)
      (nhds (0 : ℝ))
      (nhds (∫ n : sphere (0 : EuclideanThree) 1,
        φ ((0 : ℝ) • n.1) ∂(volume : Measure EuclideanThree).toSphere)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Filter.Eventually.of_forall (fun r =>
        (hφ.comp (by fun_prop : Continuous
          (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).measurable.aestronglyMeasurable)
    · exact ⟨C, Filter.Eventually.of_forall (fun r =>
        Filter.Eventually.of_forall (fun n => hC (r • n.1)))⟩
    · exact Filter.Eventually.of_forall (fun n => by
        simpa only [Function.comp_def, zero_smul] using
          hφ.continuousAt.tendsto.comp
            (show Tendsto (fun r : ℝ => r • n.1) (nhds 0) (nhds 0) from by
              convert (by fun_prop : Continuous (fun r : ℝ => r • n.1)).continuousAt.tendsto
                using 1; simp))
  have hscaled := (tendsto_const_nhds.mul hmean :
    Tendsto (fun r : ℝ => (4 * Real.pi)⁻¹ *
      ∫ n : sphere (0 : EuclideanThree) 1,
        φ (r • n.1) ∂(volume : Measure EuclideanThree).toSphere)
      (nhds 0) (nhds ((4 * Real.pi)⁻¹ *
        ∫ n : sphere (0 : EuclideanThree) 1,
          φ ((0 : ℝ) • n.1) ∂(volume : Measure EuclideanThree).toSphere)))
  change Tendsto (greenSphericalMean φ) (nhds 0)
    (nhds (greenSphericalMean φ 0)) at hscaled
  rwa [green_spherical_mean_zero] at hscaled

/-- The source-value limit applies directly to Mathlib's compactly
supported smooth spatial tests. -/
theorem green_spherical_mean_test_tendsto_zero
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    Tendsto (greenSphericalMean φ) (nhds (0 : ℝ)) (nhds (φ 0)) := by
  apply green_spherical_mean_tendsto_zero φ φ.continuous
  exact ⟨‖(φ : BoundedContinuousFunction EuclideanThree ℝ)‖,
    fun x => by
      simpa only [TestFunction.coe_toBoundedContinuousFunction] using
        (BoundedContinuousFunction.norm_coe_le_norm
          (φ : BoundedContinuousFunction EuclideanThree ℝ) x)⟩

end Continuance.SourcePairFiltering
