import Mathlib

/-!
# PUB07 Proposition 4.1: exact algebraic endpoint threshold

This module proves the source potential's square completion and its strict
positivity criterion over all nonnegative scale factors. It does not yet prove
existence of an expanding FLRW solution or its proper/conformal time endpoints.
-/

namespace Continuance.ReciprocalRadiation

/-- The source conformal-time Friedmann potential. -/
noncomputable def radiationPotential (m k Λ a : ℝ) : ℝ :=
  m / 3 - k * a^2 + Λ / 3 * a^4

/-- The squared Einstein-static radius, for positive curvature and Λ. -/
noncomputable def criticalRadiusSq (k Λ : ℝ) : ℝ :=
  3 * k / (2 * Λ)

theorem critical_radius_sq_nonneg {k Λ : ℝ}
    (hk : 0 ≤ k) (hΛ : 0 < Λ) :
    0 ≤ criticalRadiusSq k Λ := by
  unfold criticalRadiusSq
  positivity

/-- The exact minimum identity printed as equation (16) in the source. -/
theorem radiation_potential_square_completion
    (m k Λ a : ℝ) (hΛ : Λ ≠ 0) :
    radiationPotential m k Λ a =
      Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 +
        m / 3 - 3 * k^2 / (4 * Λ) := by
  unfold radiationPotential criticalRadiusSq
  field_simp
  ring

/-- Evaluation at the nonnegative critical scale factor. -/
theorem radiation_potential_at_critical
    (m k Λ : ℝ) (hk : 0 ≤ k) (hΛ : 0 < Λ) :
    radiationPotential m k Λ (Real.sqrt (criticalRadiusSq k Λ)) =
      m / 3 - 3 * k^2 / (4 * Λ) := by
  rw [radiation_potential_square_completion m k Λ _ (ne_of_gt hΛ),
    Real.sq_sqrt (critical_radius_sq_nonneg hk hΛ)]
  ring

/-- The source's strict algebraic threshold: no forbidden or turning radius
on the nonnegative scale-factor half-line exactly when `m Λ > 9 k²/4`. -/
theorem radiation_potential_pos_iff_threshold
    (m k Λ : ℝ) (hk : 0 ≤ k) (hΛ : 0 < Λ) :
    (∀ a : ℝ, 0 ≤ a → 0 < radiationPotential m k Λ a) ↔
      m * Λ > 9 / 4 * k^2 := by
  have hden : 0 < 12 * Λ := by positivity
  have hconstant :
      m / 3 - 3 * k^2 / (4 * Λ) =
        (4 * m * Λ - 9 * k^2) / (12 * Λ) := by
    field_simp
    ring
  constructor
  · intro h
    have hcrit := h (Real.sqrt (criticalRadiusSq k Λ))
      (Real.sqrt_nonneg _)
    rw [radiation_potential_at_critical m k Λ hk hΛ,
      hconstant] at hcrit
    have hmul := mul_pos hcrit hden
    have hne : 12 * Λ ≠ 0 := ne_of_gt hden
    rw [div_mul_cancel₀ _ hne] at hmul
    nlinarith
  · intro h a ha
    rw [radiation_potential_square_completion m k Λ a (ne_of_gt hΛ)]
    have hnum : 0 < 4 * m * Λ - 9 * k^2 := by nlinarith
    have hquot : 0 < (4 * m * Λ - 9 * k^2) / (12 * Λ) :=
      div_pos hnum hden
    have hsquare : 0 ≤ Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 := by
      positivity
    rw [show Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 +
        m / 3 - 3 * k^2 / (4 * Λ) =
        Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 +
          (4 * m * Λ - 9 * k^2) / (12 * Λ) from by
      rw [← hconstant]
      ring]
    exact add_pos_of_nonneg_of_pos hsquare hquot

/-- At the reciprocal fixed-point parameter relation the source potential
has its exact Einstein-static double zero. -/
theorem radiation_potential_fixed_double_root
    (m k Λ a : ℝ) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) :
    radiationPotential m k Λ a =
      Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 := by
  have hden : 12 * Λ ≠ 0 := by positivity
  have hnum : 4 * m * Λ - 9 * k^2 = 0 := by nlinarith
  calc
    radiationPotential m k Λ a =
        Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 +
          (4 * m * Λ - 9 * k^2) / (12 * Λ) := by
      rw [radiation_potential_square_completion m k Λ a (ne_of_gt hΛ)]
      field_simp
      ring
    _ = Λ / 3 * (a^2 - criticalRadiusSq k Λ)^2 := by
      rw [hnum]
      ring

theorem radiation_potential_fixed_not_strictly_positive
    (m k Λ : ℝ) (hk : 0 ≤ k) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) :
    ¬ ∀ a : ℝ, 0 ≤ a → 0 < radiationPotential m k Λ a := by
  intro h
  have hcrit := h (Real.sqrt (criticalRadiusSq k Λ))
    (Real.sqrt_nonneg _)
  rw [radiation_potential_at_critical m k Λ hk hΛ] at hcrit
  have hzero : m / 3 - 3 * k^2 / (4 * Λ) = 0 := by
    field_simp
    nlinarith [hfixed]
  rw [hzero] at hcrit
  exact (lt_irrefl 0 hcrit)

end Continuance.ReciprocalRadiation
