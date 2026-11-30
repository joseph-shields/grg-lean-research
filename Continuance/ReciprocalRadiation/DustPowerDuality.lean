import Continuance.ReciprocalRadiation.SignedLocalContinuation

/-!
# PUB07: reciprocal dust coefficients and conserved-fluid powers

These are scale-factor identities in the homogeneous conformal equations.
They do not assert microscopic conversion or positivity of a signed
continued matter state.
-/

namespace Continuance.ReciprocalRadiation

/-- Source old radiation–dust conformal polynomial. -/
noncomputable def radiationDustPotential (mr dm k Λ a : ℝ) : ℝ :=
  mr / 3 + dm / 3 * a - k * a^2 + Λ / 3 * a^4

/-- Source transformed polynomial for positive scale-factor magnitudes. -/
noncomputable def reciprocalDustPotential (mr dm k Λ b a : ℝ) : ℝ :=
  b^2 * Λ / 3 - k * a^2 + dm / (3 * b) * a^3 +
    mr / (3 * b^2) * a^4

/-- The signed chart has the opposite coefficient on the odd cubic term. -/
noncomputable def signedReciprocalDustPotential (mr dm k Λ b a : ℝ) : ℝ :=
  b^2 * Λ / 3 - k * a^2 - dm / (3 * b) * a^3 +
    mr / (3 * b^2) * a^4

theorem reciprocal_dust_potential_identity
    (mr dm k Λ b a : ℝ) (hb : b ≠ 0) (ha : a ≠ 0) :
    (b / a^2)^2 * radiationDustPotential mr dm k Λ a =
      reciprocalDustPotential mr dm k Λ b (b / a) := by
  unfold radiationDustPotential reciprocalDustPotential
  field_simp [ha, hb]
  ring

theorem signed_reciprocal_dust_potential_identity
    (mr dm k Λ b a : ℝ) (hb : b ≠ 0) (ha : a ≠ 0) :
    (b / a^2)^2 * radiationDustPotential mr dm k Λ a =
      signedReciprocalDustPotential mr dm k Λ b (-b / a) := by
  unfold radiationDustPotential signedReciprocalDustPotential
  field_simp [ha, hb]
  ring

theorem reciprocal_dust_radius_hasDerivAt
    {a : ℝ → ℝ} {η v b : ℝ} (ha : a η ≠ 0)
    (hderiv : HasDerivAt a v η) :
    HasDerivAt (fun ξ => b / a ξ) (-b * v / (a η)^2) η := by
  simpa [reciprocalScale] using reciprocal_scale_hasDerivAt ha hderiv

theorem reciprocal_dust_equation
    {a : ℝ → ℝ} {η v mr dm k Λ b : ℝ}
    (hb : b ≠ 0) (ha : a η ≠ 0)
    (hold : v^2 = radiationDustPotential mr dm k Λ (a η)) :
    (-b * v / (a η)^2)^2 =
      reciprocalDustPotential mr dm k Λ b (b / a η) := by
  rw [← reciprocal_dust_potential_identity mr dm k Λ b (a η) hb ha,
    ← hold]
  ring

/-- The source exponent of a separately conserved constant-`w` fluid. -/
def conservedFluidPower (w : ℝ) : ℝ := 1 - 3 * w

/-- Equation-of-state exponent induced by `p ↦ 4-p`. -/
noncomputable def reciprocalFluidW (w : ℝ) : ℝ := -(2 / 3) - w

theorem reciprocal_fluid_power (w : ℝ) :
    conservedFluidPower (reciprocalFluidW w) =
      4 - conservedFluidPower w := by
  dsimp [conservedFluidPower, reciprocalFluidW]
  ring

/-- Exact transformation of any real conformal-polynomial power on a positive
inversion domain. The factor `b^(p-2)` is absorbed into its coefficient. -/
theorem reciprocal_real_power (a b p : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (b / a^2)^2 * a^p = b^(p - 2) * (b / a)^(4 - p) := by
  have hba : 0 < b / a := div_pos hb ha
  have hba2 : 0 < b / a^2 := div_pos hb (pow_pos ha 2)
  have hlog : Real.log (b / a^2) * 2 + Real.log a * p =
      Real.log b * (p - 2) + Real.log (b / a) * (4 - p) := by
    rw [Real.log_div (ne_of_gt hb) (pow_ne_zero 2 (ne_of_gt ha)),
      Real.log_div (ne_of_gt hb) (ne_of_gt ha), Real.log_pow]
    ring
  calc
    (b / a^2)^2 * a^p =
        Real.exp (Real.log (b / a^2) * 2) * Real.exp (Real.log a * p) := by
          rw [← Real.rpow_two, Real.rpow_def_of_pos hba2,
            Real.rpow_def_of_pos ha]
    _ = Real.exp (Real.log b * (p - 2)) *
          Real.exp (Real.log (b / a) * (4 - p)) := by
            rw [← Real.exp_add, ← Real.exp_add, hlog]
    _ = b^(p - 2) * (b / a)^(4 - p) := by
          rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hba]

theorem reciprocal_dust_to_effective_wall :
    reciprocalFluidW 0 = -(2 / 3) ∧
      conservedFluidPower 0 = 1 ∧
      conservedFluidPower (reciprocalFluidW 0) = 3 := by
  norm_num [conservedFluidPower, reciprocalFluidW]

theorem reciprocal_radiation_to_cosmological :
    reciprocalFluidW (1 / 3) = -1 ∧
      conservedFluidPower (1 / 3) = 0 ∧
      conservedFluidPower (-1) = 4 := by
  norm_num [conservedFluidPower, reciprocalFluidW]

end Continuance.ReciprocalRadiation
