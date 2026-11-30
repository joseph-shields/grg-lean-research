import Continuance.SourcePairFiltering.AngularYukawa
import Continuance.OrbitalQuadrupole.ContinuousSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Coordinate zonal solid-angle identity

This connects the coordinate solid-angle integral already used for PUB06
to the cosine-angle integral used for PUB04. It does not identify coordinate
solid angle with the Haar-derived measure on the unit sphere.
-/

namespace Continuance.SourcePairFiltering

open Continuance.OrbitalQuadrupole

/-- Polar-angle substitution `u = cos θ` for a continuous zonal function. -/
theorem coordinate_polar_zonal (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ theta in (0 : ℝ)..Real.pi,
      Real.sin theta * F (Real.cos theta)) =
      ∫ u in (-1 : ℝ)..1, F u := by
  have hderiv : ∀ theta ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt Real.cos (-Real.sin theta) theta := by
    intro theta _
    exact Real.hasDerivAt_cos theta
  have hchange := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos)
    (f' := fun theta => -Real.sin theta) (g := F)
    hderiv (by fun_prop) hF
  simp only [Function.comp_def, Real.cos_zero, Real.cos_pi] at hchange
  calc
    (∫ theta in (0 : ℝ)..Real.pi,
      Real.sin theta * F (Real.cos theta)) =
        -(∫ theta in (0 : ℝ)..Real.pi,
          F (Real.cos theta) * -Real.sin theta) := by
          rw [← intervalIntegral.integral_neg]
          congr 1
          funext theta
          ring
    _ = ∫ u in (-1 : ℝ)..1, F u := by
      rw [hchange]
      rw [intervalIntegral.integral_symm]
      ring

/-- Normalized coordinate solid angle pushes a continuous zonal function
to the uniform cosine-angle integral. -/
theorem coordinate_solid_angle_zonal (F : ℝ → ℝ) (hF : Continuous F) :
    (1 / (4 * Real.pi) : ℝ) *
      solidAngleIntegral (fun n => F (n 2)) =
      (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, F u := by
  unfold solidAngleIntegral
  have hpoint (theta phi : ℝ) :
      Real.sin theta * F ((sphericalPoint theta phi) 2) =
        Real.sin theta * F (Real.cos theta) := by
    simp [sphericalPoint]
  simp_rw [hpoint]
  have hinner (theta : ℝ) :
      (∫ phi in (0 : ℝ)..(2 * Real.pi),
        Real.sin theta * F (Real.cos theta)) =
      (2 * Real.pi) * (Real.sin theta * F (Real.cos theta)) := by
    simp
    ring
  simp_rw [hinner]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hscalar (theta : ℝ) :
      (1 / (4 * Real.pi) : ℝ) *
          ((2 * Real.pi) * (Real.sin theta * F (Real.cos theta))) =
        (1 / 2 : ℝ) * (Real.sin theta * F (Real.cos theta)) := by
    field_simp
    ring
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hscalar]
  rw [intervalIntegral.integral_const_mul, coordinate_polar_zonal F hF]

/-- A globally continuous extension of the exterior Yukawa angular kernel. -/
private noncomputable def clippedAngularKernel (kappa R r : ℝ) (u : ℝ) : ℝ :=
  angularYukawaKernel kappa R r (min 1 (max (-1) u))

private theorem clipped_angular_kernel_continuous
    {kappa R r : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    Continuous (clippedAngularKernel kappa R r) := by
  have hpos (u : ℝ) :
      0 < angularDistance R r (min 1 (max (-1) u)) :=
    angular_distance_positive hR hr (min_le_left _ _)
  unfold clippedAngularKernel angularYukawaKernel angularDistance
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro u
    simpa [angularDistance] using ne_of_gt (hpos u)

/-- The coordinate-sphere Yukawa shell average is the checked cosine-angle
average, for every nonnegative shell radius outside the source. -/
theorem coordinate_angular_yukawa_average
    {kappa R r : ℝ} (hk : 0 ≤ kappa) (hr : 0 ≤ r) (hR : r < R) :
    (1 / (4 * Real.pi) : ℝ) *
      solidAngleIntegral (fun n => angularYukawaKernel kappa R r (n 2)) =
      Real.exp (-kappa * R) / R * sphericalFormKernel kappa r := by
  let F := clippedAngularKernel kappa R r
  have hF := clipped_angular_kernel_continuous (kappa := kappa) hr hR
  have hpoint (theta : ℝ) :
      F (Real.cos theta) = angularYukawaKernel kappa R r (Real.cos theta) := by
    unfold F clippedAngularKernel
    have hlo : (-1 : ℝ) ≤ Real.cos theta := Real.neg_one_le_cos theta
    have hhi : Real.cos theta ≤ 1 := Real.cos_le_one theta
    simp [max_eq_right hlo, min_eq_right hhi]
  have hangle (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
      F u = angularYukawaKernel kappa R r u := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    unfold F clippedAngularKernel
    simp [max_eq_right hu.1, min_eq_right hu.2]
  calc
    (1 / (4 * Real.pi) : ℝ) *
        solidAngleIntegral (fun n => angularYukawaKernel kappa R r (n 2)) =
      (1 / (4 * Real.pi) : ℝ) * solidAngleIntegral (fun n => F (n 2)) := by
        congr 1
        unfold solidAngleIntegral
        apply intervalIntegral.integral_congr
        intro theta _
        apply intervalIntegral.integral_congr
        intro phi _
        simpa [sphericalPoint] using congrArg (fun x => Real.sin theta * x) (hpoint theta).symm
    _ = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, F u :=
      coordinate_solid_angle_zonal F hF
    _ = (1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1, angularYukawaKernel kappa R r u := by
          congr 1
          apply intervalIntegral.integral_congr
          intro u hu
          exact hangle u hu
    _ = _ := angular_yukawa_integral hk hr hR

end Continuance.SourcePairFiltering
