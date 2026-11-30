import Continuance.SourcePairFiltering.FiniteSpatialSource
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# PUB04 Corollary 6.3: deterministic two-distance error

The distances here are exact and the two relative errors are bounded
separately. The logarithms are positive-argument logarithms because
each error budget is strictly below one.
-/

namespace Continuance.SourcePairFiltering

/-- The two sharp one-sided logarithmic bounds for separate relative
error budgets. -/
theorem two_distance_log_error_bounds
    {delta₁ delta₂ error₁ error₂ : ℝ}
    (hd₁ : 0 ≤ delta₁) (hd₂ : 0 ≤ delta₂)
    (hd₁lt : delta₁ < 1) (hd₂lt : delta₂ < 1)
    (he₁ : |error₁| ≤ delta₁) (he₂ : |error₂| ≤ delta₂) :
    -(Real.log ((1 + delta₂) / (1 - delta₁))) ≤
      Real.log (1 + error₁) - Real.log (1 + error₂) ∧
    Real.log (1 + error₁) - Real.log (1 + error₂) ≤
      Real.log ((1 + delta₁) / (1 - delta₂)) := by
  have he₁b := abs_le.mp he₁
  have he₂b := abs_le.mp he₂
  have p₁ : 0 < 1 + error₁ := by linarith
  have p₂ : 0 < 1 + error₂ := by linarith
  have pl₁ : 0 < 1 - delta₁ := by linarith
  have pl₂ : 0 < 1 - delta₂ := by linarith
  have pu₁ : 0 < 1 + delta₁ := by linarith
  have pu₂ : 0 < 1 + delta₂ := by linarith
  have l₁ : Real.log (1 - delta₁) ≤ Real.log (1 + error₁) :=
    Real.log_le_log pl₁ (by linarith)
  have u₁ : Real.log (1 + error₁) ≤ Real.log (1 + delta₁) :=
    Real.log_le_log p₁ (by linarith)
  have l₂ : Real.log (1 - delta₂) ≤ Real.log (1 + error₂) :=
    Real.log_le_log pl₂ (by linarith)
  have u₂ : Real.log (1 + error₂) ≤ Real.log (1 + delta₂) :=
    Real.log_le_log p₂ (by linarith)
  rw [Real.log_div pu₂.ne' pl₁.ne', Real.log_div pu₁.ne' pl₂.ne']
  constructor <;> linarith

/-- The source's deterministic bound for the inverse-range error,
using exact radii and separately bounded relative errors. -/
theorem deterministic_two_distance_error_bound
    {delta₁ delta₂ error₁ error₂ radius₁ radius₂ : ℝ}
    (hd₁ : 0 ≤ delta₁) (hd₂ : 0 ≤ delta₂)
    (hd₁lt : delta₁ < 1) (hd₂lt : delta₂ < 1)
    (he₁ : |error₁| ≤ delta₁) (he₂ : |error₂| ≤ delta₂)
    (hr : radius₁ < radius₂) :
    |(Real.log (1 + error₁) - Real.log (1 + error₂)) /
      (radius₂ - radius₁)| ≤
      max (Real.log ((1 + delta₂) / (1 - delta₁)))
        (Real.log ((1 + delta₁) / (1 - delta₂))) /
      (radius₂ - radius₁) := by
  obtain ⟨hl, hu⟩ := two_distance_log_error_bounds
    hd₁ hd₂ hd₁lt hd₂lt he₁ he₂
  have hpos : 0 < radius₂ - radius₁ := sub_pos.mpr hr
  rw [abs_div, abs_of_pos hpos]
  apply (div_le_div_iff_of_pos_right hpos).2
  exact abs_le.mpr ⟨by
    have h := le_max_left
      (Real.log ((1 + delta₂) / (1 - delta₁)))
      (Real.log ((1 + delta₁) / (1 - delta₂)))
    linarith, by
    have h := le_max_right
      (Real.log ((1 + delta₂) / (1 - delta₁)))
      (Real.log ((1 + delta₁) / (1 - delta₂)))
    linarith⟩

/-- Apply the error bound to the actual positive normalized signals:
each measurement is its exact signal times one plus its relative
error. The exact signals may have any positive amplitudes. -/
theorem measured_two_distance_rate_error_bound
    {signal₁ signal₂ delta₁ delta₂ error₁ error₂ radius₁ radius₂ : ℝ}
    (hs₁ : 0 < signal₁) (hs₂ : 0 < signal₂)
    (hd₁ : 0 ≤ delta₁) (hd₂ : 0 ≤ delta₂)
    (hd₁lt : delta₁ < 1) (hd₂lt : delta₂ < 1)
    (he₁ : |error₁| ≤ delta₁) (he₂ : |error₂| ≤ delta₂)
    (hr : radius₁ < radius₂) :
    |(Real.log (signal₁ * (1 + error₁)) -
        Real.log (signal₂ * (1 + error₂))) /
        (radius₂ - radius₁) -
      (Real.log signal₁ - Real.log signal₂) /
        (radius₂ - radius₁)| ≤
      max (Real.log ((1 + delta₂) / (1 - delta₁)))
        (Real.log ((1 + delta₁) / (1 - delta₂))) /
      (radius₂ - radius₁) := by
  have hb₁ := abs_le.mp he₁
  have hb₂ := abs_le.mp he₂
  have hp₁ : 0 < 1 + error₁ := by linarith
  have hp₂ : 0 < 1 + error₂ := by linarith
  rw [Real.log_mul hs₁.ne' hp₁.ne', Real.log_mul hs₂.ne' hp₂.ne']
  have h :
      ((Real.log signal₁ + Real.log (1 + error₁) -
        (Real.log signal₂ + Real.log (1 + error₂))) /
        (radius₂ - radius₁) -
        (Real.log signal₁ - Real.log signal₂) /
          (radius₂ - radius₁)) =
      (Real.log (1 + error₁) - Real.log (1 + error₂)) /
        (radius₂ - radius₁) := by ring
  rw [h]
  exact deterministic_two_distance_error_bound
    hd₁ hd₂ hd₁lt hd₂lt he₁ he₂ hr

/-- The manuscript's corollary for an exact fixed-amplitude
exponential at two exact radii. -/
theorem exponential_two_distance_error_bound
    {amplitude kappa delta₁ delta₂ error₁ error₂ radius₁ radius₂ : ℝ}
    (ha : 0 < amplitude)
    (hd₁ : 0 ≤ delta₁) (hd₂ : 0 ≤ delta₂)
    (hd₁lt : delta₁ < 1) (hd₂lt : delta₂ < 1)
    (he₁ : |error₁| ≤ delta₁) (he₂ : |error₂| ≤ delta₂)
    (hr : radius₁ < radius₂) :
    |(Real.log ((amplitude * Real.exp (-kappa * radius₁)) *
          (1 + error₁)) -
        Real.log ((amplitude * Real.exp (-kappa * radius₂)) *
          (1 + error₂))) /
        (radius₂ - radius₁) - kappa| ≤
      max (Real.log ((1 + delta₂) / (1 - delta₁)))
        (Real.log ((1 + delta₁) / (1 - delta₂))) /
      (radius₂ - radius₁) := by
  have bound := measured_two_distance_rate_error_bound
    (mul_pos ha (Real.exp_pos (-kappa * radius₁)))
    (mul_pos ha (Real.exp_pos (-kappa * radius₂)))
    hd₁ hd₂ hd₁lt hd₂lt he₁ he₂ hr
  rw [finite_source_two_distance_rate ha hr] at bound
  exact bound

/-- Opposite endpoint signs attain the lower logarithmic error. -/
theorem two_distance_lower_endpoint
    {delta₁ delta₂ : ℝ} (hd₁ : delta₁ < 1) (hd₂ : 0 ≤ delta₂) :
    Real.log (1 - delta₁) - Real.log (1 + delta₂) =
      -Real.log ((1 + delta₂) / (1 - delta₁)) := by
  have p₁ : 1 - delta₁ ≠ 0 := ne_of_gt (by linarith)
  have p₂ : 1 + delta₂ ≠ 0 := ne_of_gt (by linarith)
  rw [Real.log_div p₂ p₁]
  ring

/-- Opposite endpoint signs attain the upper logarithmic error. -/
theorem two_distance_upper_endpoint
    {delta₁ delta₂ : ℝ} (hd₁ : 0 ≤ delta₁) (hd₂ : delta₂ < 1) :
    Real.log (1 + delta₁) - Real.log (1 - delta₂) =
      Real.log ((1 + delta₁) / (1 - delta₂)) := by
  have p₁ : 1 + delta₁ ≠ 0 := ne_of_gt (by linarith)
  have p₂ : 1 - delta₂ ≠ 0 := ne_of_gt (by linarith)
  exact (Real.log_div p₁ p₂).symm

end Continuance.SourcePairFiltering
