import Continuance.SourcePairFiltering.GreenTestPolarReduction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# PUB04: differentiating the physical spherical test average

The first radial derivative is an angular average of the actual spatial
gradient in the radial direction. The second derivative and the angular
Laplacian identity remain separate.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Filter

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The radial directional derivative of a smooth test, averaged over the
actual Haar-derived unit sphere. -/
noncomputable def greenSphericalMeanFirst
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ n : sphere (0 : EuclideanThree) 1,
      (fderiv ℝ φ (r • n.1)) n.1
        ∂(volume : Measure EuclideanThree).toSphere

/-- The physical spherical mean has the expected first derivative at every
radius, including zero. The bounded derivative follows from smooth compact
support rather than being assumed. -/
theorem green_spherical_mean_hasDerivAt
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) :
    HasDerivAt (greenSphericalMean φ) (greenSphericalMeanFirst φ r) r := by
  have hderiv_cont : Continuous (fderiv ℝ φ) :=
    φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hderiv_cont.bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) φ.hasCompactSupport)
  have hF : HasDerivAt
      (fun t : ℝ => ∫ n : sphere (0 : EuclideanThree) 1,
        φ (t • n.1) ∂(volume : Measure EuclideanThree).toSphere)
      (∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ (r • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (α := sphere (0 : EuclideanThree) 1)
      (μ := (volume : Measure EuclideanThree).toSphere)
      (𝕜 := ℝ) (E := ℝ)
      (F := fun t n => φ (t • n.1))
      (F' := fun t n => (fderiv ℝ φ (t • n.1)) n.1)
      (s := Set.univ) (bound := fun _ => C) (by simp)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall (fun t =>
        (φ.continuous.comp (by fun_prop : Continuous
          (fun n : sphere (0 : EuclideanThree) 1 => t • n.1))).measurable.aestronglyMeasurable)
    · apply Integrable.of_bound
        ((φ.continuous.comp (by fun_prop : Continuous
          (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).measurable.aestronglyMeasurable)
        ‖(φ : BoundedContinuousFunction EuclideanThree ℝ)‖
      exact Filter.Eventually.of_forall (fun n => by
        simpa only [TestFunction.coe_toBoundedContinuousFunction, Function.comp_def] using
          (BoundedContinuousFunction.norm_coe_le_norm
            (φ : BoundedContinuousFunction EuclideanThree ℝ) (r • n.1)))
    · have hc : Continuous (fun n : sphere (0 : EuclideanThree) 1 =>
          (fderiv ℝ φ (r • n.1)) n.1) := by
        exact (hderiv_cont.comp (by fun_prop : Continuous
          (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).clm_apply
          (by fun_prop : Continuous
            (fun n : sphere (0 : EuclideanThree) 1 => n.1))
      exact hc.measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun n x _ => by
        have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
        calc
          ‖(fderiv ℝ φ (x • n.1)) n.1‖ ≤
              ‖fderiv ℝ φ (x • n.1)‖ * ‖n.1‖ :=
                (fderiv ℝ φ (x • n.1)).le_opNorm n.1
          _ = ‖fderiv ℝ φ (x • n.1)‖ := by rw [hn, mul_one]
          _ ≤ C := hC _)
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun n x _ => by
        have hsmul : HasDerivAt (fun t : ℝ => t • n.1) n.1 x := by
          simpa using (hasDerivAt_id x).smul_const n.1
        have hd : DifferentiableAt ℝ φ (x • n.1) :=
          (φ.contDiff.differentiable (by simp)).differentiableAt
        simpa only [Function.comp_def] using
          hd.hasFDerivAt.comp_hasDerivAt x hsmul)
  change HasDerivAt
    (fun t : ℝ => (4 * Real.pi)⁻¹ *
      ∫ n : sphere (0 : EuclideanThree) 1,
        φ (t • n.1) ∂(volume : Measure EuclideanThree).toSphere)
    ((4 * Real.pi)⁻¹ *
      ∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ (r • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere) r
  exact hF.const_mul (4 * Real.pi)⁻¹

/-- The first radial derivative of a smooth compactly supported spatial
test's spherical mean is continuous at the source. -/
theorem green_spherical_mean_first_continuousAt_zero
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    ContinuousAt (greenSphericalMeanFirst φ) 0 := by
  have hDcont : Continuous (fderiv ℝ φ) :=
    φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hDcont.bounded_above_of_compact_support
    (HasCompactSupport.fderiv (𝕜 := ℝ) φ.hasCompactSupport)
  have hmean : Tendsto
      (fun r : ℝ => ∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ (r • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere)
      (nhds (0 : ℝ))
      (nhds (∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ ((0 : ℝ) • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Filter.Eventually.of_forall (fun r => by
        have hc : Continuous (fun n : sphere (0 : EuclideanThree) 1 =>
            (fderiv ℝ φ (r • n.1)) n.1) := by
          exact (hDcont.comp (by fun_prop : Continuous
            (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).clm_apply
              (by fun_prop : Continuous
                (fun n : sphere (0 : EuclideanThree) 1 => n.1))
        exact hc.measurable.aestronglyMeasurable)
    · exact ⟨C, Filter.Eventually.of_forall (fun r =>
        Filter.Eventually.of_forall (fun n => by
          have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
          calc
            ‖(fderiv ℝ φ (r • n.1)) n.1‖ ≤
                ‖fderiv ℝ φ (r • n.1)‖ * ‖n.1‖ :=
                  (fderiv ℝ φ (r • n.1)).le_opNorm n.1
            _ = ‖fderiv ℝ φ (r • n.1)‖ := by rw [hn, mul_one]
            _ ≤ C := hC _))⟩
    · exact Filter.Eventually.of_forall (fun n => by
        have hc : Continuous (fun r : ℝ =>
            (fderiv ℝ φ (r • n.1)) n.1) := by
          exact (hDcont.comp (by fun_prop : Continuous
            (fun r : ℝ => r • n.1))).clm_apply continuous_const
        simpa only [zero_smul] using (hc.continuousAt (x := (0 : ℝ))).tendsto)
  have hscaled := (tendsto_const_nhds.mul hmean :
    Tendsto (greenSphericalMeanFirst φ) (nhds (0 : ℝ))
      (nhds (greenSphericalMeanFirst φ 0)))
  exact hscaled


end Continuance.SourcePairFiltering
