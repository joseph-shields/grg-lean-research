import Continuance.ScheduledRecovery.Damage
import Mathlib.Tactic.IntervalCases

/-!
# Complete-period finite certificates for PUB02 Table 2

These checks count the actual sampled records of every state in each
advertised finite prime-field example. They supplement, and do not replace,
the general distance and recovery theorems.
-/

namespace Continuance.ScheduledRecovery

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The Hamming weight of the actual first-register record at times
`0, ..., length - 1`. -/
def completePeriodWeight (modulus length : ℕ)
    (state : Fin 2 → ZMod modulus) : ℕ :=
  supportWeight (sampledRecord 1 (fun index : Fin length => index.val) state)

/-- Number of initial states with one specified complete-period weight. -/
def completePeriodWeightCount (modulus length weight : ℕ) [NeZero modulus] : ℕ :=
  ((Finset.univ : Finset (Fin 2 → ZMod modulus)).filter
    (fun state => completePeriodWeight modulus length state = weight)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Every state modulo seven has weight zero or fourteen, with the
precise multiplicities printed in Table 2. -/
theorem modulo7_complete_period_weights :
    completePeriodWeightCount 7 16 0 = 1 ∧
    completePeriodWeightCount 7 16 14 = 48 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- All 121 modulo-eleven states have the three printed weight classes. -/
theorem modulo11_complete_period_weights :
    completePeriodWeightCount 11 10 0 = 1 ∧
    completePeriodWeightCount 11 10 9 = 100 ∧
    completePeriodWeightCount 11 10 10 = 20 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- All 361 modulo-nineteen states have the three printed weight classes. -/
theorem modulo19_complete_period_weights :
    completePeriodWeightCount 19 18 0 = 1 ∧
    completePeriodWeightCount 19 18 17 = 324 ∧
    completePeriodWeightCount 19 18 18 = 36 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The actual sixteen-reading record modulo seven has distance fourteen. -/
theorem modulo7_complete_period_distance :
    scheduleStateDistance 7 1 (fun index : Fin 16 => index.val) = 14 := by
  unfold scheduleStateDistance
  rw [record_separation_weights_eq]
  change minimumCompositeSupport
    (scheduledSamplingMatrix (1 : ZMod 7) (fun index : Fin 16 => index.val)) = 14
  apply minimum_support_eq_of_certificate _ 14 ![1, 0] (by decide) (by decide)
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The actual ten-reading record modulo eleven has distance nine. -/
theorem modulo11_complete_period_distance :
    scheduleStateDistance 11 1 (fun index : Fin 10 => index.val) = 9 := by
  unfold scheduleStateDistance
  rw [record_separation_weights_eq]
  change minimumCompositeSupport
    (scheduledSamplingMatrix (1 : ZMod 11) (fun index : Fin 10 => index.val)) = 9
  apply minimum_support_eq_of_certificate _ 9 ![1, 0] (by decide) (by decide)
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- The actual eighteen-reading record modulo nineteen has distance seventeen. -/
theorem modulo19_complete_period_distance :
    scheduleStateDistance 19 1 (fun index : Fin 18 => index.val) = 17 := by
  unfold scheduleStateDistance
  rw [record_separation_weights_eq]
  change minimumCompositeSupport
    (scheduledSamplingMatrix (1 : ZMod 19) (fun index : Fin 18 => index.val)) = 17
  apply minimum_support_eq_of_certificate _ 17 ![1, 0] (by decide) (by decide)
  decide

/-- The first zero index of the scalar recurrence modulo seven. -/
theorem modulo7_complete_period_rank : samplingRank (1 : ZMod 7) = 8 := by
  apply sampling_rank_eq_of_first_zero (1 : ZMod 7) 8 (by decide) (by decide)
  intro index positive earlier
  interval_cases index <;> decide

/-- The first zero index of the scalar recurrence modulo eleven. -/
theorem modulo11_complete_period_rank : samplingRank (1 : ZMod 11) = 10 := by
  apply sampling_rank_eq_of_first_zero (1 : ZMod 11) 10 (by decide) (by decide)
  intro index positive earlier
  interval_cases index <;> decide

/-- The first zero index of the scalar recurrence modulo nineteen. -/
theorem modulo19_complete_period_rank : samplingRank (1 : ZMod 19) = 18 := by
  apply sampling_rank_eq_of_first_zero (1 : ZMod 19) 18 (by decide) (by decide)
  intro index positive earlier
  interval_cases index <;> decide

/-- The first return of the actual modulo-seven sampling row is at sixteen. -/
theorem modulo7_complete_period_length :
    samplingRow (1 : ZMod 7) 16 = (1, 0) ∧
    ∀ time : ℕ, 0 < time → time < 16 →
      samplingRow (1 : ZMod 7) time ≠ (1, 0) := by
  constructor
  · decide
  · intro time positive earlier
    interval_cases time <;> decide

/-- The first return of the actual modulo-eleven sampling row is at ten. -/
theorem modulo11_complete_period_length :
    samplingRow (1 : ZMod 11) 10 = (1, 0) ∧
    ∀ time : ℕ, 0 < time → time < 10 →
      samplingRow (1 : ZMod 11) time ≠ (1, 0) := by
  constructor
  · decide
  · intro time positive earlier
    interval_cases time <;> decide

/-- The first return of the actual modulo-nineteen sampling row is at eighteen. -/
theorem modulo19_complete_period_length :
    samplingRow (1 : ZMod 19) 18 = (1, 0) ∧
    ∀ time : ℕ, 0 < time → time < 18 →
      samplingRow (1 : ZMod 19) time ≠ (1, 0) := by
  constructor
  · decide
  · intro time positive earlier
    interval_cases time <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- No modulo-seven state has an unlisted weight. -/
theorem modulo7_complete_period_weight_classes :
    ∀ state : Fin 2 → ZMod 7,
      completePeriodWeight 7 16 state = 0 ∨
        completePeriodWeight 7 16 state = 14 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- No modulo-eleven state has an unlisted weight. -/
theorem modulo11_complete_period_weight_classes :
    ∀ state : Fin 2 → ZMod 11,
      completePeriodWeight 11 10 state = 0 ∨
        completePeriodWeight 11 10 state = 9 ∨
          completePeriodWeight 11 10 state = 10 := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- No modulo-nineteen state has an unlisted weight. -/
theorem modulo19_complete_period_weight_classes :
    ∀ state : Fin 2 → ZMod 19,
      completePeriodWeight 19 18 state = 0 ∨
        completePeriodWeight 19 18 state = 17 ∨
          completePeriodWeight 19 18 state = 18 := by
  decide

end Continuance.ScheduledRecovery
