import Continuance.SourcePairFiltering.SphereHaarNormalization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Euclidean geometry of the screened-source angle

This identifies the paper's scalar angular distance with the actual
three-dimensional Euclidean distance from a spherical shell point to an
observation point on the third coordinate axis.
-/

namespace Continuance.SourcePairFiltering

open scoped InnerProductSpace
open Continuance.OrbitalQuadrupole
open WithLp

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

noncomputable def verticalAxis : EuclideanThree :=
  EuclideanSpace.single (2 : Fin 3) 1

theorem vertical_axis_unit : ‖verticalAxis‖ = 1 := by
  simp [verticalAxis]

theorem vertical_axis_inner (n : EuclideanThree) :
    ⟪verticalAxis, n⟫_ℝ = n 2 := by
  simp [verticalAxis, EuclideanSpace.inner_single_left]

/-- The paper's angular-distance radicand is the square of the actual
Euclidean distance between an axial observation and a unit shell point. -/
theorem euclidean_three_angular_distance_sq
    (R r : ℝ) (n : EuclideanThree) (hn : ‖n‖ = 1) :
    ‖R • verticalAxis - r • n‖ ^ 2 =
      R ^ 2 + r ^ 2 - 2 * R * r * n 2 := by
  rw [norm_sub_sq_real]
  rw [norm_smul, norm_smul, vertical_axis_unit, hn]
  rw [real_inner_smul_left, real_inner_smul_right, vertical_axis_inner]
  simp only [Real.norm_eq_abs, mul_one]
  nlinarith [sq_abs R, sq_abs r]

/-- Exact Euclidean realization of the paper's exterior angular distance. -/
theorem euclidean_three_angular_distance
    (R r : ℝ) (n : EuclideanThree) (hn : ‖n‖ = 1) :
    ‖R • verticalAxis - r • n‖ = angularDistance R r (n 2) := by
  rw [angularDistance, ← euclidean_three_angular_distance_sq R r n hn]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

noncomputable def coordinateSpherePoint (theta phi : ℝ) : EuclideanThree :=
  toLp 2 (sphericalPoint theta phi)

theorem coordinate_sphere_point_unit (theta phi : ℝ) :
    ‖coordinateSpherePoint theta phi‖ = 1 := by
  have hs : ‖coordinateSpherePoint theta phi‖ ^ 2 = 1 := by
    have hs0 := spherical_point_unit theta phi
    simp only [dotProduct, Fin.sum_univ_three] at hs0
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [coordinateSpherePoint, PiLp.toLp_apply]
    nlinarith [hs0]
  nlinarith [norm_nonneg (coordinateSpherePoint theta phi)]

/-- The paper's scalar angle is the actual distance of a coordinate shell
point from an axial observation point in three-dimensional Euclidean space. -/
theorem coordinate_spherical_yukawa_distance
    (R r theta phi : ℝ) :
    ‖R • verticalAxis - r • coordinateSpherePoint theta phi‖ =
      angularDistance R r (Real.cos theta) := by
  rw [euclidean_three_angular_distance R r _
    (coordinate_sphere_point_unit theta phi)]
  simp [coordinateSpherePoint, sphericalPoint]

theorem coordinate_spherical_yukawa_kernel
    (kappa R r theta phi : ℝ) :
    Real.exp (-kappa *
        ‖R • verticalAxis - r • coordinateSpherePoint theta phi‖) /
      ‖R • verticalAxis - r • coordinateSpherePoint theta phi‖ =
      angularYukawaKernel kappa R r (Real.cos theta) := by
  simp [angularYukawaKernel, coordinate_spherical_yukawa_distance]

/-- The exterior Yukawa shell identity stated with an actual Euclidean
source-to-observation displacement and the coordinate solid-angle integral. -/
theorem coordinate_euclidean_yukawa_shell
    {kappa R r : ℝ} (hk : 0 ≤ kappa) (hr : 0 ≤ r) (hR : r < R) :
    (1 / (4 * Real.pi) : ℝ) *
      solidAngleIntegral (fun v =>
        Real.exp (-kappa * ‖R • verticalAxis - r •
            (toLp 2 v : EuclideanThree)‖) /
          ‖R • verticalAxis - r • (toLp 2 v : EuclideanThree)‖) =
      Real.exp (-kappa * R) / R * sphericalFormKernel kappa r := by
  have hpoint (theta phi : ℝ) :
      Real.exp (-kappa * ‖R • verticalAxis - r •
          (toLp 2 (sphericalPoint theta phi) : EuclideanThree)‖) /
        ‖R • verticalAxis - r •
          (toLp 2 (sphericalPoint theta phi) : EuclideanThree)‖ =
      angularYukawaKernel kappa R r ((sphericalPoint theta phi) 2) := by
    simpa [coordinateSpherePoint, sphericalPoint] using
      coordinate_spherical_yukawa_kernel kappa R r theta phi
  calc
    (1 / (4 * Real.pi) : ℝ) *
        solidAngleIntegral (fun v =>
          Real.exp (-kappa * ‖R • verticalAxis - r •
              (toLp 2 v : EuclideanThree)‖) /
            ‖R • verticalAxis - r • (toLp 2 v : EuclideanThree)‖) =
      (1 / (4 * Real.pi) : ℝ) *
        solidAngleIntegral (fun v => angularYukawaKernel kappa R r (v 2)) := by
          congr 1
          unfold solidAngleIntegral
          apply intervalIntegral.integral_congr
          intro theta _
          apply intervalIntegral.integral_congr
          intro phi _
          exact congrArg (fun x => Real.sin theta * x) (hpoint theta phi)
    _ = _ := coordinate_angular_yukawa_average hk hr hR

end Continuance.SourcePairFiltering
