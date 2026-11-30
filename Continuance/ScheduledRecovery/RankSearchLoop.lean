import Continuance.ScheduledRecovery.PrimeDirections

/-!
# First-zero rank loop

The supplied PUB02 `rank_of_apparition` loop starts at `(0,1)`, advances
`(a,b)` to `(b,a+kappa*b)` modulo a prime, and checks the first coordinate
after each step. These statements identify its mathematical loop invariant
and the unique first successful index in its `1..p+1` search range.
They do not model Python's input parser or exception machinery.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- The pair held by the source-shaped one-step loop after `steps` updates. -/
def rankLoopPair {prime : ℕ} (coefficient : ZMod prime) (steps : ℕ) :
    ZMod prime × ZMod prime :=
  (advance coefficient)^[steps] (0, 1)

@[simp] theorem rank_loop_pair_zero {prime : ℕ} (coefficient : ZMod prime) :
    rankLoopPair coefficient 0 = (0, 1) := rfl

/-- One source loop iteration performs exactly the recurrence update. -/
theorem rank_loop_pair_step {prime : ℕ} (coefficient : ZMod prime) (steps : ℕ) :
    rankLoopPair coefficient (steps + 1) =
      ((rankLoopPair coefficient steps).2,
        (rankLoopPair coefficient steps).1 +
          coefficient * (rankLoopPair coefficient steps).2) := by
  simp [rankLoopPair, Function.iterate_succ_apply', advance]

/-- At every loop boundary, the registers are consecutive recurrence terms. -/
theorem rank_loop_pair_invariant {prime : ℕ} (coefficient : ZMod prime) (steps : ℕ) :
    rankLoopPair coefficient steps =
      (recurrenceCoefficient coefficient steps,
       recurrenceCoefficient coefficient (steps + 1)) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rank_loop_pair_step, ih]
      apply Prod.ext
      · rfl
      · simpa only [Nat.succ_eq_add_one, show steps + 1 + 1 = steps + 2 by omega,
          add_comm] using (coefficient_step coefficient steps).symm

/-- A source loop zero test succeeds precisely on multiples of the rank. -/
theorem rank_loop_zero_iff_rank_dvd (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) (steps : ℕ) :
    (rankLoopPair coefficient steps).1 = 0 ↔ samplingRank coefficient ∣ steps := by
  rw [rank_loop_pair_invariant]
  exact coefficient_zero_iff_rank_dvd coefficient steps

/-- The rank is found in the source loop's bounded search, with no earlier hit. -/
theorem rank_loop_first_hit (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) :
    1 ≤ samplingRank coefficient ∧ samplingRank coefficient ≤ prime + 1 ∧
    (rankLoopPair coefficient (samplingRank coefficient)).1 = 0 ∧
    ∀ steps, 1 ≤ steps → steps < samplingRank coefficient →
      (rankLoopPair coefficient steps).1 ≠ 0 := by
  have bounds := prime_sampling_rank_bounds prime coefficient
  refine ⟨by omega, bounds.2, ?_, ?_⟩
  · exact (rank_loop_zero_iff_rank_dvd prime coefficient _).mpr (dvd_refl _)
  · intro steps positive earlier zero
    have divides := (rank_loop_zero_iff_rank_dvd prime coefficient steps).mp zero
    exact (Nat.le_of_dvd positive divides).not_gt earlier

end Continuance.ScheduledRecovery
