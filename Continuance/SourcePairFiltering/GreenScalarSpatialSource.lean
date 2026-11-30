import Continuance.SourcePairFiltering.GreenScalarWeakLimit
import Mathlib.Tactic

/-!
# PUB04: scalar three-dimensional Yukawa point source

The checked physical polar integral and positive-radius weak source identity
combine to prove the ordinary spatial distributional equation for each scalar
Yukawa sector, including the massless case `κ = 0`. The compactly supported
spatial test and its Euclidean Laplacian are the actual Mathlib test functions.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory Metric Set
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : E3) 1
noncomputable def greenScalarOperatorTest
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤ :=
  -(greenTestLaplacian φ) + kappa ^ 2 • φ

theorem green_scalar_operator_test_apply
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) (x : E3) :
    greenScalarOperatorTest φ kappa x =
      -greenTestLaplacian φ x + kappa ^ 2 * φ x := by
  simp [greenScalarOperatorTest, smul_eq_mul]


private theorem green_sphere_test_integrable
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r : ℝ) :
    Integrable (fun n : S3 => ψ (r • n.1)) ((volume : Measure E3).toSphere) := by
  have hc : Continuous (fun n : S3 => ψ (r • n.1)) :=
    ψ.continuous.comp (by fun_prop)
  have hi := hc.continuousOn.integrableOn_compact
    (μ := (volume : Measure E3).toSphere)
    (show IsCompact (Set.univ : Set S3) from isCompact_univ)
  simpa only [integrableOn_univ] using hi

theorem green_scalar_operator_mean
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa r : ℝ) :
    greenSphericalMean (greenScalarOperatorTest φ kappa) r =
      -greenSphericalMean (greenTestLaplacian φ) r +
        kappa ^ 2 * greenSphericalMean φ r := by
  have hiL := green_sphere_test_integrable (greenTestLaplacian φ) r
  have hiP := green_sphere_test_integrable φ r
  unfold greenSphericalMean
  have hpoint (n : S3) :
      greenScalarOperatorTest φ kappa (r • n.1) =
      -greenTestLaplacian φ (r • n.1) + kappa ^ 2 * φ (r • n.1) :=
    green_scalar_operator_test_apply φ kappa _
  simp_rw [hpoint]
  have hint :
      (∫ n : S3, -greenTestLaplacian φ (r • n.1) +
        kappa ^ 2 * φ (r • n.1) ∂(volume : Measure E3).toSphere) =
      -(∫ n : S3, greenTestLaplacian φ (r • n.1) ∂(volume : Measure E3).toSphere) +
      kappa ^ 2 * (∫ n : S3, φ (r • n.1) ∂(volume : Measure E3).toSphere) := by
    calc
      _ = (∫ n : S3, -greenTestLaplacian φ (r • n.1) ∂(volume : Measure E3).toSphere) +
          (∫ n : S3, kappa ^ 2 * φ (r • n.1) ∂(volume : Measure E3).toSphere) := by
            exact integral_add hiL.neg (hiP.const_mul _)
      _ = _ := by rw [integral_neg, integral_const_mul]
  rw [hint]
  ring

/-- The actual three-dimensional Yukawa kernel has the scalar weak point
source on every compactly supported smooth spatial test. -/
theorem point_yukawa_spatial_weak_source
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) (hk : 0 ≤ kappa) :
    (∫ x : E3, greenScalarOperatorTest φ kappa x * yukawaRadial kappa ‖x‖) =
      4 * Real.pi * φ 0 := by
  have hweak := green_spherical_weak_integral_Ioi_eq_source φ kappa
  calc
    _ = ∫ r in Ioi (0 : ℝ), r ^ 2 * yukawaRadial kappa r *
        (4 * Real.pi * greenSphericalMean (greenScalarOperatorTest φ kappa) r) :=
      point_yukawa_test_polar_integral kappa hk (greenScalarOperatorTest φ kappa)
    _ = ∫ r in Ioi (0 : ℝ), -(4 * Real.pi) *
        yukawaRadialWeakIntegrand kappa
          (greenSphericalMean φ) (greenSphericalMeanFirst φ)
          (greenSphericalMeanSecond φ) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [green_scalar_operator_mean φ kappa r,
        green_spherical_weak_integrand_spatial φ kappa r hr]
      ring
    _ = -(4 * Real.pi) *
        (∫ r in Ioi (0 : ℝ), yukawaRadialWeakIntegrand kappa
          (greenSphericalMean φ) (greenSphericalMeanFirst φ)
          (greenSphericalMeanSecond φ) r) := by rw [integral_const_mul]
    _ = 4 * Real.pi * φ 0 := by linear_combination (4 * Real.pi) * hweak

theorem point_yukawa_normalized_distributional_source
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) (hk : 0 ≤ kappa) :
    (∫ x : E3, greenScalarOperatorTest φ kappa x *
      (yukawaRadial kappa ‖x‖ / (4 * Real.pi))) = φ 0 := by
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  have h := point_yukawa_spatial_weak_source φ kappa hk
  have heq :
      (∫ x : E3, greenScalarOperatorTest φ kappa x *
        (yukawaRadial kappa ‖x‖ / (4 * Real.pi))) =
      (∫ x : E3, greenScalarOperatorTest φ kappa x *
        yukawaRadial kappa ‖x‖) / (4 * Real.pi) := by
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  rw [heq, h]
  field_simp [hpi]
end Continuance.SourcePairFiltering
