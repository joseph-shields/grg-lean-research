import Continuance.ScheduledRecovery.Examples

/-!
# Consecutive-word consistency

The manuscript's recurrence equations are an exact test of whether a whole
consecutive scalar word can come from its first two readings. This is a
mathematical specification; the Python input parser and decoder have separate
software-correctness obligations.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- The first-coordinate stream of the recurrence from a supplied initial pair. -/
def consecutiveReadings {R : Type*} [CommRing R] (coefficient : R)
    (initial : R × R) (time : ℕ) : R :=
  ((advance coefficient)^[time] initial).1

/-- The next first-coordinate reading is the current second coordinate. -/
theorem consecutive_next {R : Type*} [CommRing R] (coefficient : R)
    (initial : R × R) (time : ℕ) :
    consecutiveReadings coefficient initial (time + 1) =
      ((advance coefficient)^[time] initial).2 := by
  simp [consecutiveReadings, Function.iterate_succ_apply', advance]

/-- Every true recurrence record has zero consecutive syndrome. -/
theorem consecutive_syndrome_zero {R : Type*} [CommRing R] (coefficient : R)
    (initial : R × R) (time : ℕ) :
    consecutiveReadings coefficient initial (time + 2) =
      coefficient * consecutiveReadings coefficient initial (time + 1) +
        consecutiveReadings coefficient initial time := by
  rw [show time + 2 = time + 1 + 1 by omega,
    consecutive_next coefficient initial (time + 1)]
  rw [Function.iterate_succ_apply', consecutive_next coefficient initial time]
  simp [advance, consecutiveReadings]
  ring

/-- A word satisfying every syndrome equation is exactly the record selected
by its first two entries. This includes all finite prefixes. -/
theorem consecutive_syndrome_iff_record {R : Type*} [CommRing R]
    (coefficient : R) (word : ℕ → R) :
    (∀ time, word (time + 2) = coefficient * word (time + 1) + word time) ↔
      word = consecutiveReadings coefficient (word 0, word 1) := by
  constructor
  · intro syndrome
    funext time
    induction time using Nat.twoStepInduction with
    | zero => rfl
    | one => simp [consecutive_next]
    | more time first second =>
        rw [syndrome, consecutive_syndrome_zero]
        rw [first, second]
  · intro agrees time
    rw [agrees]
    exact consecutive_syndrome_zero coefficient (word 0, word 1) time

end Continuance.ScheduledRecovery
