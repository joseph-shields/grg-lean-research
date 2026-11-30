import Continuance.SourcePairFiltering.CoordinateZonal
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Three-dimensional Haar sphere normalization

Mathlib's polar decomposition defines `volume.toSphere` on the unit sphere.
This module computes its total mass in three dimensions. Equality with the
coordinate solid-angle pushforward remains a separate measure theorem.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The Haar-derived unit-sphere measure has total mass `4π` in three
dimensions. -/
theorem euclidean_three_toSphere_total :
    (volume : Measure EuclideanThree).toSphere.real Set.univ =
      4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / (3 : ℝ))]
  ring

/-- Three-dimensional Lebesgue integration of an arbitrary radial integrand
has the familiar `4π r²` weight. -/
theorem euclidean_three_radial_integral (f : ℝ → ℝ) :
    (∫ x : EuclideanThree, f ‖x‖) =
      4 * Real.pi *
        (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r) := by
  have h := MeasureTheory.integral_fun_norm_addHaar
    (μ := (volume : Measure EuclideanThree)) f
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, Nat.reduceSub,
    nsmul_eq_mul, smul_eq_mul] at h
  have hcoeff :
      3 * (volume : Measure EuclideanThree).real (ball 0 1) =
        4 * Real.pi := by
    simpa only [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
      Nat.cast_ofNat] using euclidean_three_toSphere_total
  calc
    (∫ x : EuclideanThree, f ‖x‖) =
        (3 * (volume : Measure EuclideanThree).real (ball 0 1)) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r) := by
            rw [h]
            ring
    _ = _ := by rw [hcoeff]

/-- The concrete radial measure used to represent spherical spatial
densities from three-dimensional Lebesgue measure. -/
noncomputable abbrev positiveRadiusVolume : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

noncomputable def euclideanRadialDensity (rho : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2 * rho r

/-- A three-dimensional spherical density and its concrete radial
representation have identical total mass. -/
theorem euclidean_three_radial_mass (rho : ℝ → ℝ) :
    (∫ x : EuclideanThree, rho ‖x‖) =
      ∫ r, euclideanRadialDensity rho r ∂positiveRadiusVolume := by
  rw [euclidean_three_radial_integral]
  unfold euclideanRadialDensity positiveRadiusVolume
  simp_rw [show ∀ r : ℝ, 4 * Real.pi * r ^ 2 * rho r =
      (4 * Real.pi) * (r ^ 2 * rho r) from fun r => by ring]
  rw [MeasureTheory.integral_const_mul]

/-- The manuscript's three-dimensional spherical form factor agrees
exactly with the radial model's form factor. -/
theorem euclidean_three_radial_form_factor (rho : ℝ → ℝ) (kappa : ℝ) :
    spatialFormFactor (volume : Measure EuclideanThree)
        (fun x => rho ‖x‖) (fun x => ‖x‖) kappa =
      spatialFormFactor positiveRadiusVolume
        (euclideanRadialDensity rho) id kappa := by
  unfold spatialFormFactor
  let f : ℝ → ℝ := fun r => rho r * sphericalFormKernel kappa r
  change (∫ x : EuclideanThree, f ‖x‖) = _
  calc
    (∫ x : EuclideanThree, f ‖x‖) =
        4 * Real.pi * (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r) :=
      euclidean_three_radial_integral f
    _ = ∫ r, euclideanRadialDensity rho r *
        sphericalFormKernel kappa (id r) ∂positiveRadiusVolume := by
          unfold euclideanRadialDensity positiveRadiusVolume f
          simp_rw [show ∀ r : ℝ,
              4 * Real.pi * r ^ 2 * rho r * sphericalFormKernel kappa (id r) =
                (4 * Real.pi) *
                  (r ^ 2 * (rho r * sphericalFormKernel kappa r)) from
                    fun r => by simp only [id_eq]; ring]
          rw [MeasureTheory.integral_const_mul]

end Continuance.SourcePairFiltering
