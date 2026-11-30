import Continuance.SourcePairFiltering.GreenSphereRotations
import Mathlib.Tactic

/-!
# PUB04: the physical spherical-mean Laplacian identity

The three checked coordinate-rotation variations and their generator algebra
give an identity for the integral of the actual Euclidean spatial Laplacian.
Dividing by the positive squared radius gives the normalized Haar-sphere mean
identity needed for the distributional Green equation.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory Metric
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : E3) 1
theorem green_rotation_pointwise
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r : ℝ) (n : S3) :
    ((greenSpatialHessian φ (r • n.1)) (r • greenSkew01 n.1)) (r • greenSkew01 n.1) +
      (fderiv ℝ φ (r • n.1)) (r • greenSkew01 (greenSkew01 n.1)) +
    (((greenSpatialHessian φ (r • n.1)) (r • greenSkew02 n.1)) (r • greenSkew02 n.1) +
      (fderiv ℝ φ (r • n.1)) (r • greenSkew02 (greenSkew02 n.1))) +
    (((greenSpatialHessian φ (r • n.1)) (r • greenSkew12 n.1)) (r • greenSkew12 n.1) +
      (fderiv ℝ φ (r • n.1)) (r • greenSkew12 (greenSkew12 n.1))) +
    r ^ 2 * ((greenSpatialHessian φ (r • n.1)) n.1) n.1 =
    r ^ 2 * greenTestLaplacian φ (r • n.1) -
      2 * r * (fderiv ℝ φ (r • n.1)) n.1 := by
  have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have hH := green_skew_hessian_identity (greenSpatialHessian φ (r • n.1)) n.1
  rw [hn] at hH
  rw [green_hessian_trace_eq_laplacian] at hH
  norm_num at hH
  have hG := green_skew_acceleration_sum n.1
  have hG' :
      (fderiv ℝ φ (r • n.1)) (greenSkew01 (greenSkew01 n.1)) +
      (fderiv ℝ φ (r • n.1)) (greenSkew02 (greenSkew02 n.1)) +
      (fderiv ℝ φ (r • n.1)) (greenSkew12 (greenSkew12 n.1)) =
      -2 * (fderiv ℝ φ (r • n.1)) n.1 := by
    calc
      _ = (fderiv ℝ φ (r • n.1))
        (greenSkew01 (greenSkew01 n.1) + greenSkew02 (greenSkew02 n.1) +
          greenSkew12 (greenSkew12 n.1)) := by simp [map_add]
      _ = _ := by rw [hG]; simp [map_smul]
  simp only [map_smul, smul_apply, smul_eq_mul]
  linear_combination r ^ 2 * hH + r * hG'

private theorem green_sphere_integrable {f : S3 → ℝ} (hf : Continuous f) :
    Integrable f ((volume : Measure E3).toSphere) := by
  have hi := hf.continuousOn.integrableOn_compact
    (μ := (volume : Measure E3).toSphere)
    (show IsCompact (Set.univ : Set S3) from isCompact_univ)
  simpa only [integrableOn_univ] using hi

private theorem green_variation_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r : ℝ) (s : E3 → E3) (hs : Continuous s) :
    Integrable (fun n : S3 =>
      ((greenSpatialHessian φ (r • n.1)) (r • s n.1)) (r • s n.1) +
        (fderiv ℝ φ (r • n.1)) (r • s (s n.1)))
      ((volume : Measure E3).toSphere) := by
  apply green_sphere_integrable
  have hn : Continuous (fun n : S3 => n.1) := continuous_subtype_val
  have hrad : Continuous (fun n : S3 => r • n.1) := hn.const_smul r
  have hv : Continuous (fun n : S3 => r • s n.1) := (hs.comp hn).const_smul r
  have ha : Continuous (fun n : S3 => r • s (s n.1)) :=
    (hs.comp (hs.comp hn)).const_smul r
  exact (((green_test_hessian_continuous φ).comp hrad).clm_apply hv).clm_apply hv |>.add
    (((φ.contDiff.continuous_fderiv (by simp)).comp hrad).clm_apply ha)


private noncomputable def greenVariation (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r : ℝ) (s : E3 → E3) (n : S3) : ℝ :=
  ((greenSpatialHessian φ (r • n.1)) (r • s n.1)) (r • s n.1) +
    (fderiv ℝ φ (r • n.1)) (r • s (s n.1))

theorem green_sphere_rotation_integral_identity
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (r : ℝ) :
    r ^ 2 * (∫ n : S3, greenTestLaplacian φ (r • n.1)
      ∂(volume : Measure E3).toSphere) =
    r ^ 2 * (∫ n : S3, (greenSpatialHessian φ (r • n.1) n.1) n.1
      ∂(volume : Measure E3).toSphere) +
    2 * r * (∫ n : S3, (fderiv ℝ φ (r • n.1)) n.1
      ∂(volume : Measure E3).toSphere) := by
  have hi01 := green_variation_integrable φ r greenSkew01 green_skew01_continuous
  have hi02 := green_variation_integrable φ r greenSkew02 green_skew02_continuous
  have hi12 := green_variation_integrable φ r greenSkew12 green_skew12_continuous
  have h01 : (∫ n : S3, greenVariation φ r greenSkew01 n ∂(volume : Measure E3).toSphere) = 0 :=
    green_sphere_rotation01_variation_zero φ r
  have h02 : (∫ n : S3, greenVariation φ r greenSkew02 n ∂(volume : Measure E3).toSphere) = 0 :=
    green_sphere_rotation02_variation_zero φ r
  have h12 : (∫ n : S3, greenVariation φ r greenSkew12 n ∂(volume : Measure E3).toSphere) = 0 :=
    green_sphere_rotation12_variation_zero φ r
  have hzero : (∫ n : S3,
      (greenVariation φ r greenSkew01 n + greenVariation φ r greenSkew02 n) +
        greenVariation φ r greenSkew12 n ∂(volume : Measure E3).toSphere) = 0 := by
    calc
      _ = (∫ n : S3, greenVariation φ r greenSkew01 n +
          greenVariation φ r greenSkew02 n ∂(volume : Measure E3).toSphere) +
          (∫ n : S3, greenVariation φ r greenSkew12 n ∂(volume : Measure E3).toSphere) := by
            exact integral_add (hi01.add hi02) hi12
      _ = ((∫ n : S3, greenVariation φ r greenSkew01 n ∂(volume : Measure E3).toSphere) +
          (∫ n : S3, greenVariation φ r greenSkew02 n ∂(volume : Measure E3).toSphere)) +
          (∫ n : S3, greenVariation φ r greenSkew12 n ∂(volume : Measure E3).toSphere) := by
            exact congrArg (fun z : ℝ => z + ∫ n : S3, greenVariation φ r greenSkew12 n ∂(volume : Measure E3).toSphere)
              (integral_add hi01 hi02)
      _ = 0 := by rw [h01, h02, h12]; norm_num
  have hp (n : S3) :
      greenVariation φ r greenSkew01 n + greenVariation φ r greenSkew02 n +
        greenVariation φ r greenSkew12 n =
      r ^ 2 * greenTestLaplacian φ (r • n.1) -
        2 * r * (fderiv ℝ φ (r • n.1)) n.1 -
        r ^ 2 * (greenSpatialHessian φ (r • n.1) n.1) n.1 := by
    dsimp [greenVariation]
    linarith [green_rotation_pointwise φ r n]
  have hzero' : (∫ n : S3,
      r ^ 2 * greenTestLaplacian φ (r • n.1) -
        2 * r * (fderiv ℝ φ (r • n.1)) n.1 -
        r ^ 2 * (greenSpatialHessian φ (r • n.1) n.1) n.1
      ∂(volume : Measure E3).toSphere) = 0 := by
    convert hzero using 1
    congr 1
    funext n
    exact (hp n).symm
  have hiL : Integrable (fun n : S3 => greenTestLaplacian φ (r • n.1))
      ((volume : Measure E3).toSphere) :=
    green_sphere_integrable ((greenTestLaplacian φ).continuous.comp (by fun_prop))
  have hiG := green_radial_gradient_integrable φ r
  have hiH := green_radial_hessian_integrable φ r
  let fL : S3 → ℝ := fun n => r ^ 2 * greenTestLaplacian φ (r • n.1)
  let fG : S3 → ℝ := fun n => 2 * r * (fderiv ℝ φ (r • n.1)) n.1
  let fH : S3 → ℝ := fun n => r ^ 2 * (greenSpatialHessian φ (r • n.1) n.1) n.1
  have hfL : Integrable fL ((volume : Measure E3).toSphere) := hiL.const_mul _
  have hfG : Integrable fG ((volume : Measure E3).toSphere) := hiG.const_mul _
  have hfH : Integrable fH ((volume : Measure E3).toSphere) := hiH.const_mul _
  have hsep :
      (∫ n : S3, fL n - fG n - fH n ∂(volume : Measure E3).toSphere) =
      (∫ n : S3, fL n ∂(volume : Measure E3).toSphere) -
      (∫ n : S3, fG n ∂(volume : Measure E3).toSphere) -
      (∫ n : S3, fH n ∂(volume : Measure E3).toSphere) := by
    calc
      _ = (∫ n : S3, fL n - fG n ∂(volume : Measure E3).toSphere) -
          (∫ n : S3, fH n ∂(volume : Measure E3).toSphere) :=
        integral_sub (hfL.sub hfG) hfH
      _ = _ := congrArg (fun z : ℝ => z - ∫ n : S3, fH n ∂(volume : Measure E3).toSphere)
        (integral_sub hfL hfG)
  change (∫ n : S3, fL n - fG n - fH n ∂(volume : Measure E3).toSphere) = 0 at hzero'
  rw [hsep] at hzero'
  dsimp [fL, fG, fH] at hzero'
  simp only [integral_const_mul] at hzero'
  linarith


/-- Spherical averaging of the ordinary spatial Laplacian is exactly the
second radial derivative plus twice the first derivative divided by radius. -/
theorem green_spherical_mean_laplacian_identity
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r : ℝ) (hr : 0 < r) :
    greenSphericalMean (greenTestLaplacian φ) r =
      greenSphericalMeanSecond φ r + (2 / r) * greenSphericalMeanFirst φ r := by
  have hraw := green_sphere_rotation_integral_identity φ r
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hraw' :
      (∫ n : S3, greenTestLaplacian φ (r • n.1) ∂(volume : Measure E3).toSphere) =
      (∫ n : S3, (greenSpatialHessian φ (r • n.1) n.1) n.1
        ∂(volume : Measure E3).toSphere) +
      (2 / r) * (∫ n : S3, (fderiv ℝ φ (r • n.1)) n.1
        ∂(volume : Measure E3).toSphere) := by
    field_simp [hr0]
    apply (mul_left_cancel₀ hr0)
    nlinarith [hraw]
  change (4 * Real.pi)⁻¹ *
      (∫ n : S3, greenTestLaplacian φ (r • n.1) ∂(volume : Measure E3).toSphere) =
      (4 * Real.pi)⁻¹ *
        (∫ n : S3, (greenSpatialHessian φ (r • n.1) n.1) n.1
          ∂(volume : Measure E3).toSphere) +
      (2 / r) * ((4 * Real.pi)⁻¹ *
        (∫ n : S3, (fderiv ℝ φ (r • n.1)) n.1
          ∂(volume : Measure E3).toSphere))
  linear_combination (4 * Real.pi)⁻¹ * hraw'
end Continuance.SourcePairFiltering
