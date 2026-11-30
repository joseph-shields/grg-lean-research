import Continuance.SourcePairFiltering.EuclideanPolarDecomposition
import Mathlib.Tactic

/-!
# Physical one-source factorization from a Haar shell identity

The exterior spatial convolution is reduced to one explicit angular theorem.
`HaarZonalPushforward.lean` proves that theorem from Mathlib's sphere measure,
and `HaarZonalConsequences.lean` removes it from the physical formulas.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- Haar sphere measure pushes the vertical coordinate to uniform
cosine-angle measure. The proof is `haar_zonal_law_checked`. -/
def HaarZonalLaw : Prop :=
  ∀ F : ℝ → ℝ, Continuous F →
    (∫ n : sphere (0 : EuclideanThree) 1,
      F (n.1 2) ∂(volume : Measure EuclideanThree).toSphere) =
        (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, F u

/-- The pure zonal measure identity evaluates the physical Haar Yukawa shell. -/
theorem haar_zonal_yukawa_shell
    (hZonal : HaarZonalLaw) {kappa R r : ℝ}
    (hk : 0 ≤ kappa) (hr : 0 < r) (hR : r < R) :
    (∫ n : sphere (0 : EuclideanThree) 1,
      euclideanYukawaKernel kappa (R • verticalAxis) (r • n.1)
        ∂(volume : Measure EuclideanThree).toSphere) =
      4 * Real.pi * (Real.exp (-kappa * R) / R) *
        sphericalFormKernel kappa r := by
  let F : ℝ → ℝ := fun u =>
    angularYukawaKernel kappa R r (min 1 (max (-1) u))
  have hF : Continuous F := by
    have hpos (u : ℝ) :
        0 < angularDistance R r (min 1 (max (-1) u)) :=
      angular_distance_positive hR hr.le (min_le_left _ _)
    unfold F angularYukawaKernel angularDistance
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro u
      simpa [angularDistance] using ne_of_gt (hpos u)
  have hclipped (u : ℝ) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
      F u = angularYukawaKernel kappa R r u := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    simp [F, max_eq_right hu.1, min_eq_right hu.2]
  have hpoint (n : sphere (0 : EuclideanThree) 1) :
      euclideanYukawaKernel kappa (R • verticalAxis) (r • n.1) =
        F (n.1 2) := by
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    have hcoord : |n.1 2| ≤ 1 := by
      have h := abs_real_inner_le_norm verticalAxis n.1
      simpa [vertical_axis_inner, vertical_axis_unit, hn] using h
    have hu : n.1 2 ∈ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact abs_le.mp hcoord
    rw [hclipped _ hu]
    unfold euclideanYukawaKernel angularYukawaKernel
    rw [euclidean_three_angular_distance R r n.1 hn]
  calc
    (∫ n : sphere (0 : EuclideanThree) 1,
        euclideanYukawaKernel kappa (R • verticalAxis) (r • n.1)
          ∂(volume : Measure EuclideanThree).toSphere) =
        ∫ n : sphere (0 : EuclideanThree) 1,
          F (n.1 2) ∂(volume : Measure EuclideanThree).toSphere := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, F u := hZonal F hF
    _ = (2 * Real.pi) * ∫ u in (-1 : ℝ)..1,
          angularYukawaKernel kappa R r u := by
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      exact hclipped u hu
    _ = _ := by
      have hscalar := angular_yukawa_integral hk hr.le hR
      nlinarith [Real.pi_pos]

/-- The actual physical spatial convolution factors once its Haar-sphere
angular shell integral is identified with the coordinate Yukawa result. -/
theorem physical_one_source_factorization_of_haar_shell
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖)
    (haar_shell : ∀ r : ℝ, 0 < r → r ≤ support →
      (∫ n : sphere (0 : EuclideanThree) 1,
        euclideanYukawaKernel kappa observation (r • n.1)
          ∂(volume : Measure EuclideanThree).toSphere) =
        4 * Real.pi *
          (Real.exp (-kappa * ‖observation‖) / ‖observation‖) *
            sphericalFormKernel kappa r) :
    sphericalDensityConvolution rho kappa observation =
      (Real.exp (-kappa * ‖observation‖) / ‖observation‖) *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rho ‖x‖) (fun x => ‖x‖) kappa := by
  let amplitude := Real.exp (-kappa * ‖observation‖) / ‖observation‖
  let radialForm : ℝ → ℝ := fun r =>
    r ^ 2 * (rho r * sphericalFormKernel kappa r)
  have hform :
      spatialFormFactor (volume : Measure EuclideanThree)
        (fun x => rho ‖x‖) (fun x => ‖x‖) kappa =
        4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), radialForm r := by
    unfold spatialFormFactor radialForm
    exact euclidean_three_radial_integral
      (fun r => rho r * sphericalFormKernel kappa r)
  calc
    sphericalDensityConvolution rho kappa observation =
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * rho r *
          (∫ n : sphere (0 : EuclideanThree) 1,
            euclideanYukawaKernel kappa observation (r • n.1)
              ∂(volume : Measure EuclideanThree).toSphere) :=
      spherical_density_convolution_radial_haar_of_normalized rho kappa support
        observation hrho hrho_normalized hrho_support hk hexterior
    _ = ∫ r in Set.Ioi (0 : ℝ), amplitude *
          ((4 * Real.pi) * radialForm r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      by_cases hs : r ≤ support
      · dsimp
        rw [haar_shell r hr hs]
        dsimp [amplitude, radialForm]
        ring
      · have hzero : rho r = 0 := hrho_support r (lt_of_not_ge hs)
        simp [hzero, radialForm]
    _ = amplitude * (4 * Real.pi *
          ∫ r in Set.Ioi (0 : ℝ), radialForm r) := by
      rw [integral_const_mul, integral_const_mul]
    _ = _ := by rw [hform]

/-- Rotation reduces the shell identity to observations on the vertical axis.
The conclusion still refers to any physical observation. -/
theorem physical_one_source_factorization_of_axial_haar_shell
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖)
    (axial_haar_shell : ∀ r : ℝ, 0 < r → r ≤ support →
      (∫ n : sphere (0 : EuclideanThree) 1,
        euclideanYukawaKernel kappa
          (‖observation‖ • verticalAxis) (r • n.1)
          ∂(volume : Measure EuclideanThree).toSphere) =
        4 * Real.pi *
          (Real.exp (-kappa * ‖observation‖) / ‖observation‖) *
            sphericalFormKernel kappa r) :
    sphericalDensityConvolution rho kappa observation =
      (Real.exp (-kappa * ‖observation‖) / ‖observation‖) *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rho ‖x‖) (fun x => ‖x‖) kappa := by
  let axial := ‖observation‖ • verticalAxis
  have hnorm : ‖axial‖ = ‖observation‖ := by
    simp [axial, norm_smul, vertical_axis_unit]
  have hexteriorAxial : support < ‖axial‖ := by
    rw [hnorm]
    exact hexterior
  have hfactor := physical_one_source_factorization_of_haar_shell
    rho kappa support axial hrho hrho_normalized hrho_support hk
    hexteriorAxial (by simpa [axial, hnorm] using axial_haar_shell)
  rw [spherical_density_convolution_axial]
  simpa [axial, hnorm] using hfactor

end Continuance.SourcePairFiltering
