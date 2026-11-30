import Continuance.ScheduledRecovery.Fibres
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Base-modulus symbol rate for PUB02

The rate is the base-`q` logarithm of the number of distinct attained
records, divided by the positive number of acquired residue symbols.
-/

namespace Continuance.ScheduledRecovery

/-- Information per acquired base-`q` residue for the actual finite-vector record. -/
noncomputable def scheduleSymbolRate (modulus coefficient firstTime : ℕ)
    [NeZero modulus] (lags : List ℕ) : ℝ :=
  Real.logb (modulus : ℝ)
    (Nat.card (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags).range : ℝ) /
    (lags.length + 1 : ℝ)

/-- An injective `m`-reading schedule has exactly `q²` attained records. -/
theorem injective_schedule_image_card (modulus coefficient firstTime : ℕ)
    [NeZero modulus] (lags : List ℕ)
    (injective : Function.Injective
      (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags :
        (ZMod modulus × ZMod modulus) →+ _)) :
    Nat.card (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags).range =
      modulus ^ 2 := by
  have divisor_one := (vector_schedule_injective_iff
    (modulus := modulus) coefficient firstTime lags).mp injective
  rw [vector_schedule_image_card, divisor_one]
  simp

/-- With `q ≥ 2` and an injective schedule, the exact base-`q` rate is `2/m`. -/
theorem injective_schedule_symbol_rate (modulus coefficient firstTime : ℕ)
    [NeZero modulus] (at_least_two : 2 ≤ modulus) (lags : List ℕ)
    (injective : Function.Injective
      (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags :
        (ZMod modulus × ZMod modulus) →+ _)) :
    scheduleSymbolRate modulus coefficient firstTime lags =
      (2 : ℝ) / (lags.length + 1 : ℝ) := by
  rw [scheduleSymbolRate, injective_schedule_image_card modulus coefficient firstTime lags injective]
  rw [Nat.cast_pow, Real.logb_pow]
  have base_gt_one : (1 : ℝ) < modulus := by exact_mod_cast (by omega : 1 < modulus)
  rw [Real.logb_self_eq_one base_gt_one]
  norm_num

end Continuance.ScheduledRecovery
