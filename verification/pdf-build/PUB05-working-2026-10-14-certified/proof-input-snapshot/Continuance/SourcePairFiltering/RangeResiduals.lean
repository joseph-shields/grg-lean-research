import Continuance.SourcePairFiltering.Leakage

/-!
# PUB04 Proposition 9.1: common-law range residuals

Four assigned positive graph levels are used in the source's exact
two-row test. The row arithmetic is independent of how experimental
inverse ranges are obtained.
-/

namespace Continuance.SourcePairFiltering

/-- Assigned nonconstant levels in the source's preparation order. -/
def assignedRangeLevel : Fin 4 → ℝ := ![28, 48, 58, 60]

/-- First division-free common-law residual. -/
def firstRangeResidual (value : Fin 4 → ℝ) : ℝ :=
  7 * value 0 - 36 * value 1 + 29 * value 2

/-- Second division-free common-law residual. -/
def secondRangeResidual (value : Fin 4 → ℝ) : ℝ :=
  4 * value 1 - 29 * value 2 + 25 * value 3

/-- The two rows annihilate the constant vector. -/
theorem range_residuals_constant :
    firstRangeResidual (fun _ => 1) = 0 ∧
    secondRangeResidual (fun _ => 1) = 0 := by
  norm_num [firstRangeResidual, secondRangeResidual]

/-- The two rows also annihilate reciprocal assigned levels. -/
theorem range_residuals_reciprocal :
    firstRangeResidual (fun i => 1 / assignedRangeLevel i) = 0 ∧
    secondRangeResidual (fun i => 1 / assignedRangeLevel i) = 0 := by
  norm_num [firstRangeResidual, secondRangeResidual, assignedRangeLevel]

/-- Acting on the level vector itself gives the source's exact
quadratic-extension response direction. -/
theorem range_residuals_level :
    firstRangeResidual assignedRangeLevel = 150 ∧
    secondRangeResidual assignedRangeLevel = 10 := by
  norm_num [firstRangeResidual, secondRangeResidual, assignedRangeLevel]

/-- The inverse-squared range implied by the specified quadratic
kinetic polynomial at a nonzero assigned level. -/
noncomputable def extendedInverseSquaredRange
    (eta zeta muSquared : ℝ) (i : Fin 4) : ℝ :=
  (eta + 1 / assignedRangeLevel i + zeta * assignedRangeLevel i) /
    muSquared

/-- Inverting the sector rate squared from
Z=I+eta L+zeta L² gives the displayed affine-reciprocal law. -/
theorem quadratic_kinetic_inverse_squared_range
    {level eta zeta muSquared : ℝ}
    (level_nonzero : level ≠ 0)
    (muSquared_nonzero : muSquared ≠ 0) :
    1 / (muSquared * level /
        (1 + eta * level + zeta * level ^ 2)) =
      (eta + 1 / level + zeta * level) / muSquared := by
  field_simp
  ring

/-- The source's two exact residuals: zero for the original linear
law, and zeta/mu² times (150,10) for the quadratic extension. -/
theorem range_residuals_and_quadratic_extension
    (eta zeta muSquared : ℝ) (muSquared_nonzero : muSquared ≠ 0) :
    firstRangeResidual
        (extendedInverseSquaredRange eta zeta muSquared) =
          zeta / muSquared * 150 ∧
    secondRangeResidual
        (extendedInverseSquaredRange eta zeta muSquared) =
          zeta / muSquared * 10 := by
  constructor <;>
    norm_num [firstRangeResidual, secondRangeResidual,
      extendedInverseSquaredRange, assignedRangeLevel] <;>
    field_simp <;> ring

/-- With no quadratic term, both source residuals vanish. -/
theorem original_range_law_residuals
    (eta muSquared : ℝ) (muSquared_nonzero : muSquared ≠ 0) :
    firstRangeResidual
        (extendedInverseSquaredRange eta 0 muSquared) = 0 ∧
    secondRangeResidual
        (extendedInverseSquaredRange eta 0 muSquared) = 0 := by
  simpa using range_residuals_and_quadratic_extension
    eta 0 muSquared muSquared_nonzero

end Continuance.SourcePairFiltering
