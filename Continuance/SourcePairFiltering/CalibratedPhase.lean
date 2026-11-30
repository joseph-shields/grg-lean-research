import Mathlib.Tactic

/-!
# PUB04 calibrated linear phase algebra

The paper's two-distance phase formula follows algebraically when an apparatus
reports the signed potential difference through the declared linear calibration.
The calibration law is a hypothesis, not a conclusion about an instrument.
-/

namespace Continuance.SourcePairFiltering

/-- Fixed-sector potential with a common coupling and an arbitrary radial envelope. -/
noncomputable def sectorPotential (C : ℝ) (F : ℝ → ℝ) (R : ℝ) : ℝ :=
  C * F R / R

/-- The printed phase contribution under an explicit unwrapped linear readout. -/
theorem calibrated_two_distance_phase_formula
    (C T ℏ R₁ R₂ phase : ℝ) (F : ℝ → ℝ)
    (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) (_hℏ : ℏ ≠ 0)
    (hcal : phase = -(T / ℏ) *
      (sectorPotential C F R₁ - sectorPotential C F R₂)) :
    phase = -(C * T / ℏ) * (F R₁ / R₁ - F R₂ / R₂) := by
  rw [hcal]
  simp only [sectorPotential]
  ring

end Continuance.SourcePairFiltering
