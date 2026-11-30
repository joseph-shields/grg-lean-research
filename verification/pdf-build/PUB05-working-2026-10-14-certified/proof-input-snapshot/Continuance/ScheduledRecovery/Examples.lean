import Continuance.ScheduledRecovery.Damage
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Exact worked examples for PUB02

These finite calculations are Lean proofs of the stated example values. The
general fibre and damage theorems are established in the preceding modules.
-/

namespace Continuance.ScheduledRecovery

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A five-step strobe retains five candidates, whereas time six repairs it. -/
theorem modulo30_strobe_and_repair (state : ZMod 30 × ZMod 30) :
    Nat.card {candidate | vectorScheduleRecord 1 0 [5, 10, 15] candidate =
      vectorScheduleRecord 1 0 [5, 10, 15] state} = 5 ∧
    Nat.card {candidate | vectorScheduleRecord 1 0 [5, 6] candidate =
      vectorScheduleRecord 1 0 [5, 6] state} = 1 := by
  simp only [vector_schedule_fibre_card]
  decide

/-- The opening nine readings are the exact recurrence output of the printed state. -/
theorem modulo30_nine_readings :
    vectorScheduleRecord 1 0 [1, 2, 3, 4, 5, 6, 7, 8]
      ((7, 11) : ZMod 30 × ZMod 30) =
      (![7, 11, 18, 29, 17, 16, 3, 19, 22] : Fin 9 → ZMod 30) := by
  decide

/-- The displayed sharpness difference has exactly the six printed nonzero readings. -/
theorem modulo30_sharp_difference_readings :
    vectorScheduleRecord 1 0 [1, 2, 3, 4, 5, 6, 7, 8]
      ((0, 15) : ZMod 30 × ZMod 30) =
      (![0, 15, 15, 0, 15, 15, 0, 15, 15] : Fin 9 → ZMod 30) := by
  decide

/-- The printed received word is three substitutions from each witness state. -/
theorem modulo30_three_error_boundary :
    (substitutionPositions (∅ : Finset (Fin 9))
      (![0, 15, 15, 0, 15, 0, 0, 0, 0] : Fin 9 → ZMod 30)
      (![0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 9 → ZMod 30)).card = 3 ∧
    (substitutionPositions (∅ : Finset (Fin 9))
      (![0, 15, 15, 0, 15, 0, 0, 0, 0] : Fin 9 → ZMod 30)
      (![0, 15, 15, 0, 15, 15, 0, 15, 15] : Fin 9 → ZMod 30)).card = 3 := by
  decide

/-- The smallest prime factor of 30 has projective sampling rank three. -/
theorem modulo2_sampling_rank : samplingRank (1 : ZMod 2) = 3 := by
  apply sampling_rank_eq_of_first_zero (1 : ZMod 2) 3 (by decide) (by decide)
  intro index positive earlier
  interval_cases index <;> decide

/-- The largest prime factor of 30 has projective sampling rank five. -/
theorem modulo5_sampling_rank : samplingRank (1 : ZMod 5) = 5 := by
  apply sampling_rank_eq_of_first_zero (1 : ZMod 5) 5 (by decide) (by decide)
  intro index positive earlier
  interval_cases index <;> decide

set_option maxRecDepth 4096 in
/-- The displayed nine-sample matrix has minimum state separation six. -/
theorem modulo30_nine_distance :
    scheduleStateDistance 30 1 (fun index : Fin 9 => index.val) = 6 := by
  have rows : scheduledSamplingMatrix (1 : ZMod 30) (fun index : Fin 9 => index.val) =
      !![1, 0; 0, 1; 1, 1; 1, 2; 2, 3; 3, 5; 5, 8; 8, 13; 13, 21] := by
    decide
  unfold scheduleStateDistance
  rw [record_separation_weights_eq]
  change minimumCompositeSupport
    (scheduledSamplingMatrix (1 : ZMod 30) (fun index : Fin 9 => index.val)) = 6
  rw [rows]
  apply minimum_support_eq_of_certificate _ 6 ![0, 15] (by decide) (by decide)
  decide

/-- Exactly the damage budgets advertised for the nine-reading schedule. -/
theorem modulo30_nine_damage_limits :
    uniformStateRecovery (modulus := 30) 1 (fun index : Fin 9 => index.val) 2 0 ∧
    uniformStateRecovery (modulus := 30) 1 (fun index : Fin 9 => index.val) 0 5 ∧
    uniformStateRecovery (modulus := 30) 1 (fun index : Fin 9 => index.val) 1 3 ∧
    ¬ uniformStateRecovery (modulus := 30) 1 (fun index : Fin 9 => index.val) 3 0 ∧
    ¬ uniformStateRecovery (modulus := 30) 1 (fun index : Fin 9 => index.val) 0 6 := by
  simp only [uniform_state_recovery_iff_distance 30 1
    (fun index : Fin 9 => index.val) 2 0 (by decide) (by decide),
    uniform_state_recovery_iff_distance 30 1
    (fun index : Fin 9 => index.val) 0 5 (by decide) (by decide),
    uniform_state_recovery_iff_distance 30 1
    (fun index : Fin 9 => index.val) 1 3 (by decide) (by decide),
    uniform_state_recovery_iff_distance 30 1
    (fun index : Fin 9 => index.val) 3 0 (by decide) (by decide),
    uniform_state_recovery_iff_distance 30 1
    (fun index : Fin 9 => index.val) 0 6 (by decide) (by decide),
    modulo30_nine_distance]
  decide

/-- The printed word with errors at times two and six has one in-budget state. -/
theorem modulo30_printed_damaged_unique :
    ∃! state : Fin 2 → ZMod 30,
      fitsDamagedRecord (∅ : Finset (Fin 9)) 2
        (![7, 11, 1, 29, 17, 16, 10, 19, 22] : Fin 9 → ZMod 30)
        (sampledRecord 1 (fun index : Fin 9 => index.val) state) := by
  apply unique_state_from_allowed_record 1 (fun index : Fin 9 => index.val)
    2 0 modulo30_nine_damage_limits.1 ![7, 11] ∅ (by decide)
  change (substitutionPositions (∅ : Finset (Fin 9))
    (![7, 11, 1, 29, 17, 16, 10, 19, 22] : Fin 9 → ZMod 30)
    (sampledRecord 1 (fun index : Fin 9 => index.val) ![7, 11])).card ≤ 2
  decide

end Continuance.ScheduledRecovery
