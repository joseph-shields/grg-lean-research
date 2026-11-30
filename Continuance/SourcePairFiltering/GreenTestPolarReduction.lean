import Continuance.SourcePairFiltering.GreenSphericalAverage
import Continuance.SourcePairFiltering.EuclideanPolarDecomposition
import Mathlib.Tactic

/-!
# PUB04: polar reduction of the point Green distribution on spatial tests

The singular Yukawa factor can be paired with every compactly supported
smooth spatial test, and its three-dimensional integral is an exact radial
integral of that test's physical sphere average. The Laplacian averaging
identity and distributional source equation are proved in subsequent modules.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- A locally integrable point Yukawa factor is integrable after pairing
with any smooth compactly supported spatial test. -/
theorem point_yukawa_test_integrable
    (kappa : ℝ) (hk : 0 ≤ kappa)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    Integrable (fun x : EuclideanThree =>
      φ x * yukawaRadial kappa ‖x‖) volume := by
  have h := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (point_yukawa_locally_integrable kappa hk)
    φ.continuous φ.hasCompactSupport
  simpa only [smul_eq_mul, pointYukawaRadial] using h

/-- Any integrable spatial pairing with a radial factor reduces to the
checked positive-radius measure and the physical Haar-sphere average. -/
theorem spatial_test_radial_polar_integral
    (f : ℝ → ℝ)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (hint : Integrable (fun x : EuclideanThree => φ x * f ‖x‖) volume) :
    (∫ x : EuclideanThree, φ x * f ‖x‖) =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * f r *
          (4 * Real.pi * greenSphericalMean φ r) := by
  have hpolar := euclidean_three_polar_iterated_integral
    (fun x : EuclideanThree => φ x * f ‖x‖) hint
  rw [hpolar]
  have hinner (s : Set.Ioi (0 : ℝ)) :
      (∫ n : sphere (0 : EuclideanThree) 1,
        φ (s.1 • n.1) * f ‖s.1 • n.1‖
          ∂(volume : Measure EuclideanThree).toSphere) =
      ∫ n : sphere (0 : EuclideanThree) 1,
        φ (s.1 • n.1) * f s.1
          ∂(volume : Measure EuclideanThree).toSphere := by
    apply integral_congr_ae
    filter_upwards with n
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    simp [norm_smul, abs_of_pos s.2.out, hn]
  simp_rw [hinner]
  let g : ℝ → ℝ := fun t =>
    ∫ n : sphere (0 : EuclideanThree) 1,
      φ (t • n.1) * f t
        ∂(volume : Measure EuclideanThree).toSphere
  change (∫ s : Set.Ioi (0 : ℝ), g s.1 ∂Measure.volumeIoiPow 2) = _
  rw [positive_radius_square_weight g]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp [g]
  rw [show (∫ n : sphere (0 : EuclideanThree) 1,
      φ (r • n.1) * f r
      ∂(volume : Measure EuclideanThree).toSphere) =
      (∫ n : sphere (0 : EuclideanThree) 1,
        φ (r • n.1) ∂(volume : Measure EuclideanThree).toSphere) *
        f r from by rw [← integral_mul_const]]
  unfold greenSphericalMean
  have hpi : 4 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- The scalar point Yukawa distribution has the physical radial test
formula for every screening rate that is nonnegative. -/
theorem point_yukawa_test_polar_integral
    (kappa : ℝ) (hk : 0 ≤ kappa)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    (∫ x : EuclideanThree, φ x * yukawaRadial kappa ‖x‖) =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * yukawaRadial kappa r *
          (4 * Real.pi * greenSphericalMean φ r) :=
  spatial_test_radial_polar_integral (yukawaRadial kappa) φ
    (point_yukawa_test_integrable kappa hk φ)

/-- Each concrete 240-root Green distribution is exactly the radial
pairing of its matrix entry with the same normalized spatial test mean. -/
theorem root_green_entry_distribution_polar
    (mu eta : ℝ) (hmu : 0 ≤ mu) (i j : Fin 240)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    rootGreenEntryDistribution mu eta i j φ =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * rootGreenMatrix mu eta r i j *
          (4 * Real.pi * greenSphericalMean φ r) := by
  have hint : Integrable (fun x : EuclideanThree =>
      φ x * rootGreenMatrix mu eta ‖x‖ i j) volume := by
    have h := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (root_green_entry_locally_integrable mu eta hmu i j)
      φ.continuous φ.hasCompactSupport
    simpa only [smul_eq_mul] using h
  rw [root_green_entry_distribution_apply mu eta hmu i j φ]
  exact spatial_test_radial_polar_integral
    (fun r => rootGreenMatrix mu eta r i j) φ hint

end Continuance.SourcePairFiltering
