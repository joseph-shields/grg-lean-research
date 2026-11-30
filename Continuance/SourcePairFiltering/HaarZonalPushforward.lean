import Continuance.SourcePairFiltering.HaarZonalCapMeasure
import Continuance.SourcePairFiltering.EuclideanShellFactorization
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-!
# Vertical-coordinate distribution of the physical sphere

The preceding module proves the area of every closed vertical cap. Here that
family of cap values determines the entire one-dimensional pushforward measure.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric
open scoped ENNReal

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

def verticalSphereCoordinate (n : sphere (0 : EuclideanThree) 1) : ℝ := n.1 2

theorem vertical_sphere_coordinate_measurable :
    Measurable verticalSphereCoordinate := by
  unfold verticalSphereCoordinate
  measurability

noncomputable def zonalSphereMeasure : Measure ℝ :=
  ((volume : Measure EuclideanThree).toSphere).map verticalSphereCoordinate

noncomputable def uniformZonalMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi) • volume.restrict (Set.Icc (-1 : ℝ) 1)

theorem zonal_sphere_measure_Ici (t : ℝ) :
    zonalSphereMeasure (Set.Ici t) =
      (volume : Measure EuclideanThree).toSphere (positiveSphereCap t) := by
  rw [zonalSphereMeasure, Measure.map_apply
    vertical_sphere_coordinate_measurable measurableSet_Ici]
  rfl

theorem uniform_zonal_measure_Ici (t : ℝ) :
    uniformZonalMeasure (Set.Ici t) =
      ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal (1 - max t (-1)) := by
  have hset : Set.Ici t ∩ Set.Icc (-1 : ℝ) 1 =
      Set.Icc (max t (-1)) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]
    constructor <;> intro h
    · exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · exact ⟨h.1.1, h.1.2, h.2⟩
  rw [uniformZonalMeasure, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ici, hset, Real.volume_Icc]
  rfl

theorem zonal_sphere_measure_Ici_eq (t : ℝ) :
    zonalSphereMeasure (Set.Ici t) = uniformZonalMeasure (Set.Ici t) := by
  have hleft : zonalSphereMeasure (Set.Ici t) ≠ ∞ := by
    rw [zonal_sphere_measure_Ici]
    finiteness
  have hright : uniformZonalMeasure (Set.Ici t) ≠ ∞ := by
    rw [uniform_zonal_measure_Ici]
    finiteness
  apply (measureReal_eq_measureReal_iff hleft hright).mp
  change (zonalSphereMeasure (Set.Ici t)).toReal =
    (uniformZonalMeasure (Set.Ici t)).toReal
  rw [zonal_sphere_measure_Ici, uniform_zonal_measure_Ici,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
  have hcap := sphere_cap_measure_all_real t
  change ((volume : Measure EuclideanThree).toSphere
    (positiveSphereCap t)).toReal = _ at hcap
  rw [hcap]
  by_cases hlow : t ≤ -1
  · rw [if_pos hlow, max_eq_right hlow]
    norm_num [ENNReal.toReal_ofReal]
    ring
  rw [if_neg hlow]
  have hmax : max t (-1) = t := max_eq_left (by linarith)
  rw [hmax]
  by_cases hhigh : 1 ≤ t
  · rw [if_pos hhigh, ENNReal.ofReal_of_nonpos (by linarith)]
    simp
  rw [if_neg hhigh, ENNReal.toReal_ofReal (by linarith)]

/-- The physical Haar-sphere vertical coordinate is exactly uniform on
`[-1,1]`, with density `2π` relative to Lebesgue measure. -/
theorem zonal_sphere_measure_eq_uniform :
    zonalSphereMeasure = uniformZonalMeasure := by
  letI : IsFiniteMeasure zonalSphereMeasure :=
    ((volume : Measure EuclideanThree).toSphere).isFiniteMeasure_map
      verticalSphereCoordinate
  exact Measure.ext_of_Ici zonalSphereMeasure uniformZonalMeasure
    zonal_sphere_measure_Ici_eq

/-- The physical Haar sphere has the same continuous zonal integral as
the paper's coordinate solid angle. -/
theorem haar_zonal_law_checked : HaarZonalLaw := by
  intro F hF
  have hmap :
      (∫ u, F u ∂zonalSphereMeasure) =
        ∫ n : sphere (0 : EuclideanThree) 1,
          F (n.1 2) ∂(volume : Measure EuclideanThree).toSphere := by
    exact integral_map_of_stronglyMeasurable
      vertical_sphere_coordinate_measurable hF.stronglyMeasurable
  calc
    (∫ n : sphere (0 : EuclideanThree) 1,
      F (n.1 2) ∂(volume : Measure EuclideanThree).toSphere) =
        ∫ u, F u ∂zonalSphereMeasure := hmap.symm
    _ = ∫ u, F u ∂uniformZonalMeasure := by
      rw [zonal_sphere_measure_eq_uniform]
    _ = (2 * Real.pi) * ∫ u in Set.Icc (-1 : ℝ) 1, F u := by
      rw [uniformZonalMeasure, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
      simp only [smul_eq_mul]
    _ = (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, F u := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [integral_Icc_eq_integral_Ioc]

end Continuance.SourcePairFiltering
