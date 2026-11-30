import Continuance.OrbitalQuadrupole.OneFullRank

/-!
# PUB06 Proposition 4.2: bounds for the printed weakest eigenvalue

These statements concern the scalar expression printed in the manuscript.
They do not yet identify it with the least eigenvalue of the actual
five-dimensional information operator; that operator bridge is open.
-/

namespace Continuance.OrbitalQuadrupole

/-- The source's candidate weakest sensitivity as a function of absolute
normal dot product. -/
noncomputable def weakestTwoFullSensitivity (c : ℝ) : ℝ :=
  (2 - Real.sqrt (1 + 3 * c ^ 2)) / 3

theorem weakest_two_full_le_half_gap (c : ℝ)
    (hc0 : 0 ≤ c) :
    weakestTwoFullSensitivity c ≤ (1 - c) / 2 := by
  have hnonneg : 0 ≤ 1 + 3 * c ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + 3 * c ^ 2)) ^ 2 = 1 + 3 * c ^ 2 :=
    Real.sq_sqrt hnonneg
  have hroot : 0 ≤ Real.sqrt (1 + 3 * c ^ 2) := Real.sqrt_nonneg _
  have htarget : (1 + 3 * c) / 2 ≤ Real.sqrt (1 + 3 * c ^ 2) := by
    nlinarith [sq_nonneg (1 - c)]
  dsimp [weakestTwoFullSensitivity]
  linarith

theorem weakest_two_full_max_at_zero (c : ℝ) :
    weakestTwoFullSensitivity c ≤ (1 / 3 : ℝ) := by
  have hsq : (Real.sqrt (1 + 3 * c ^ 2)) ^ 2 = 1 + 3 * c ^ 2 := by
    apply Real.sq_sqrt
    positivity
  have hroot : 0 ≤ Real.sqrt (1 + 3 * c ^ 2) := Real.sqrt_nonneg _
  have hrootge : 1 ≤ Real.sqrt (1 + 3 * c ^ 2) := by
    nlinarith [sq_nonneg c]
  dsimp [weakestTwoFullSensitivity]
  linarith

theorem weakest_two_full_at_zero : weakestTwoFullSensitivity 0 = (1 / 3 : ℝ) := by
  norm_num [weakestTwoFullSensitivity]

theorem weakest_two_full_eq_max_iff (c : ℝ) :
    weakestTwoFullSensitivity c = (1 / 3 : ℝ) ↔ c = 0 := by
  constructor
  · intro h
    have hs : (Real.sqrt (1 + 3 * c ^ 2)) ^ 2 = 1 + 3 * c ^ 2 := by
      apply Real.sq_sqrt
      positivity
    dsimp [weakestTwoFullSensitivity] at h
    have hr : Real.sqrt (1 + 3 * c ^ 2) = 1 := by linarith
    rw [hr] at hs
    nlinarith [sq_nonneg c]
  · intro h
    subst c
    exact weakest_two_full_at_zero

end Continuance.OrbitalQuadrupole
