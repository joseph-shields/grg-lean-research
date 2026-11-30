import Continuance.SourcePairFiltering.SphereHaarNormalization
import Mathlib.Tactic

/-!
# A sectional integral for the missing three-dimensional Haar zonal law

For a unit-ball cone with vertical threshold `0 < t < 1`, the horizontal
disk radius changes at height `t`. This file checks the resulting one-variable
volume calculation. Identifying the cone with the inverse image of a sphere
cap, and proving the Cartesian slicing formula for its volume, remain separate.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

/-- Algebraic form of the cone condition at positive cap threshold `t`:
`q` is the squared horizontal radius and `z` is the vertical coordinate. -/
theorem cap_section_cone_iff {t z q : ℝ} (ht : 0 < t) :
    t ^ 2 * (z ^ 2 + q) ≤ z ^ 2 ↔
      q ≤ z ^ 2 * (1 - t ^ 2) / t ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  constructor
  · intro h
    apply (le_div_iff₀ ht2).2
    nlinarith
  · intro h
    have h' := (le_div_iff₀ ht2).1 h
    nlinarith

/-- The conical disk radius is tighter than the unit-ball disk radius
exactly below the crossover height `t` (in squared coordinates). -/
theorem cap_section_radius_comparison_iff {t z : ℝ} (ht : 0 < t) :
    z ^ 2 * (1 - t ^ 2) / t ^ 2 ≤ 1 - z ^ 2 ↔
      z ^ 2 ≤ t ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  constructor
  · intro h
    have h' := (div_le_iff₀ ht2).1 h
    nlinarith
  · intro h
    apply (div_le_iff₀ ht2).2
    nlinarith

/-- The two disk-area profiles integrate to the cone-volume factor
`2(1-t)/3`. Multiplication by `π` gives the unit-ball volume; Mathlib's
`toSphere` multiplies it by three to obtain the cap area. -/
theorem unit_ball_cap_section_integral {t : ℝ}
    (ht : 0 < t) (_ht1 : t < 1) :
    (∫ z in (0 : ℝ)..t, z ^ 2 * ((1 - t ^ 2) / t ^ 2)) +
      (∫ z in t..1, (1 : ℝ) - z ^ 2) =
        (2 / 3 : ℝ) * (1 - t) := by
  rw [intervalIntegral.integral_mul_const]
  have hsub : (∫ z in t..1, (1 : ℝ) - z ^ 2) =
      (∫ z in t..1, (1 : ℝ)) - (∫ z in t..1, z ^ 2) :=
    intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable t 1)
      ((continuous_id.pow 2).intervalIntegrable t 1)
  rw [hsub]
  rw [integral_pow, intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  have htn : t ≠ 0 := ne_of_gt ht
  field_simp
  ring

end Continuance.SourcePairFiltering
