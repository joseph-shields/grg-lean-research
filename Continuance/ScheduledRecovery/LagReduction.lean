import Continuance.ScheduledRecovery.Fibres
import Mathlib.Data.List.Range

/-!
# One lag controls the fibre

Source: PUB02, Corollary 2.3. The gcd of a finite list of recurrence terms
is the recurrence term at the gcd of its indices. A uniform nonempty list
of positive multiples of a lag therefore has that lag as its index gcd.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- Strong divisibility reduces the complete schedule to one index gcd. -/
theorem schedule_gcd_reduction (modulus coefficient : ℕ) (lags : List ℕ) :
    commonDivisor modulus (lagWeights coefficient lags) =
      Nat.gcd modulus (recurrenceCoefficient coefficient (commonDivisor 0 lags)) := by
  induction lags with
  | nil => simp [lagWeights, commonDivisor]
  | cons lag rest induction_hypothesis =>
      change Nat.gcd (recurrenceCoefficient coefficient lag)
          (commonDivisor modulus (lagWeights coefficient rest)) =
        Nat.gcd modulus (recurrenceCoefficient coefficient (Nat.gcd lag (commonDivisor 0 rest)))
      rw [induction_hypothesis, Nat.gcd_left_comm, coefficient_strong_divisibility]

/-- Two sampling rows have a unit determinant exactly when their lag coefficient
is coprime to the modulus, also when the first acquisition is not at time zero. -/
theorem two_reading_determinant_unit_iff_gcd {modulus : ℕ} [NeZero modulus]
    (coefficient first lag : ℕ) :
    IsUnit (Matrix.det
      (samplingRows (coefficient : ZMod modulus) first (lag + 1 + first))) ↔
      Nat.gcd modulus (recurrenceCoefficient coefficient (lag + 1)) = 1 := by
  rw [sampling_determinant_offset, ← coefficient_natCast, IsUnit.mul_iff]
  simp only [isUnit_neg_one, IsUnit.pow, true_and]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]

/-- In the paper's actual two-reading record, injectivity is equivalent to a
unit sampling determinant. The lag is written as a successor to ensure two
distinct acquisition times. -/
theorem two_reading_recovery_iff_determinant_unit {modulus : ℕ} [NeZero modulus]
    (coefficient first lag : ℕ) :
    Function.Injective
      (scheduleRecord coefficient first [lag + 1] :
        (ZMod modulus × ZMod modulus) →+ _) ↔
      IsUnit (Matrix.det
        (samplingRows (coefficient : ZMod modulus) first (lag + 1 + first))) := by
  rw [schedule_record_injective_iff, two_reading_determinant_unit_iff_gcd]
  simp [lagWeights, commonDivisor, Nat.gcd_comm]

/-- The list gcd divides every entry in the list. -/
theorem common_divisor_dvd_member (modulus : ℕ) (weights : List ℕ)
    (weight : ℕ) (member : weight ∈ weights) : commonDivisor modulus weights ∣ weight := by
  induction weights with
  | nil => simp at member
  | cons first rest induction_hypothesis =>
      rcases List.mem_cons.mp member with rfl | member
      · exact Nat.gcd_dvd_left _ _
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (induction_hypothesis member)

/-- A divisor common to the modulus and every entry divides the list gcd. -/
theorem dvd_common_divisor (divisor modulus : ℕ) (weights : List ℕ)
    (modulus_divisible : divisor ∣ modulus)
    (weights_divisible : ∀ weight ∈ weights, divisor ∣ weight) :
    divisor ∣ commonDivisor modulus weights := by
  induction weights with
  | nil => exact modulus_divisible
  | cons first rest induction_hypothesis =>
      apply Nat.dvd_gcd
      · exact weights_divisible first (List.mem_cons_self ..)
      · exact induction_hypothesis (fun weight member => weights_divisible weight (List.mem_cons_of_mem _ member))

/-- Later relative acquisition times in a uniform schedule. -/
def uniformLags (lag count : ℕ) : List ℕ :=
  (List.range count).map (fun index => (index + 1) * lag)

/-- A nonempty uniform lag list has exactly the spacing as its index gcd. -/
theorem uniform_index_gcd (lag count : ℕ) :
    commonDivisor 0 (uniformLags lag (count + 1)) = lag := by
  apply Nat.dvd_antisymm
  · apply common_divisor_dvd_member 0 _ lag
    apply List.mem_map.mpr
    exact ⟨0, by simp, by simp⟩
  · apply dvd_common_divisor lag 0 _ (dvd_zero _)
    intro value member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact Nat.dvd_mul_left lag (index + 1)

/-- Uniform sampling ambiguity is the gcd of the modulus with one recurrence term. -/
theorem uniform_schedule_gcd (modulus coefficient lag count : ℕ) :
    commonDivisor modulus (lagWeights coefficient (uniformLags lag (count + 1))) =
      Nat.gcd modulus (recurrenceCoefficient coefficient lag) := by
  rw [schedule_gcd_reduction, uniform_index_gcd]

/-- Every attained uniform record has exactly the stated one-lag ambiguity. -/
theorem uniform_schedule_fibre_card {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime lag count : ℕ) (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | scheduleRecord coefficient firstTime (uniformLags lag (count + 1)) candidate =
      scheduleRecord coefficient firstTime (uniformLags lag (count + 1)) state} =
        Nat.gcd modulus (recurrenceCoefficient coefficient lag) := by
  rw [schedule_record_fibre_card, uniform_schedule_gcd]

/-- The single index-gcd formula also counts arbitrary attained scheduled records. -/
theorem reduced_schedule_fibre_card {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ) (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | scheduleRecord coefficient firstTime lags candidate =
      scheduleRecord coefficient firstTime lags state} =
        Nat.gcd modulus (recurrenceCoefficient coefficient (commonDivisor 0 lags)) := by
  rw [schedule_record_fibre_card, schedule_gcd_reduction]

/-- The two readings at zero and three leave two candidates modulo thirty. -/
theorem modulo30_pair03_fibre (state : ZMod 30 × ZMod 30) :
    Nat.card {candidate | scheduleRecord 1 0 [3] candidate = scheduleRecord 1 0 [3] state} = 2 := by
  rw [schedule_record_fibre_card]
  decide

/-- The two readings at zero and eight leave three candidates modulo thirty. -/
theorem modulo30_pair08_fibre (state : ZMod 30 × ZMod 30) :
    Nat.card {candidate | scheduleRecord 1 0 [8] candidate = scheduleRecord 1 0 [8] state} = 3 := by
  rw [schedule_record_fibre_card]
  decide

/-- The readings at three and eight leave five candidates modulo thirty. -/
theorem modulo30_pair38_fibre (state : ZMod 30 × ZMod 30) :
    Nat.card {candidate | scheduleRecord 1 3 [5] candidate = scheduleRecord 1 3 [5] state} = 5 := by
  rw [schedule_record_fibre_card]
  decide

/-- The three readings jointly recover every state despite each ambiguous pair. -/
theorem modulo30_triple_fibre (state : ZMod 30 × ZMod 30) :
    Nat.card {candidate | scheduleRecord 1 0 [3, 8] candidate = scheduleRecord 1 0 [3, 8] state} = 1 := by
  rw [schedule_record_fibre_card]
  decide

/-- The three-reading record has exactly nine hundred distinct attainable outputs. -/
theorem modulo30_triple_image :
    Nat.card (scheduleRecord (modulus := 30) 1 0 [3, 8]).range = 900 := by
  rw [schedule_record_image_card]
  decide

/-- The first ambiguous pair has four hundred and fifty distinct records. -/
theorem modulo30_pair03_image :
    Nat.card (scheduleRecord (modulus := 30) 1 0 [3]).range = 450 := by
  rw [schedule_record_image_card]
  decide

/-- The second ambiguous pair has three hundred distinct records. -/
theorem modulo30_pair08_image :
    Nat.card (scheduleRecord (modulus := 30) 1 0 [8]).range = 300 := by
  rw [schedule_record_image_card]
  decide

/-- The final ambiguous pair has one hundred and eighty distinct records. -/
theorem modulo30_pair38_image :
    Nat.card (scheduleRecord (modulus := 30) 1 3 [5]).range = 180 := by
  rw [schedule_record_image_card]
  decide

/-- The manuscript's explicit three-reading formula recovers all states modulo thirty. -/
theorem modulo30_triple_explicit_inverse (state : ZMod 30 × ZMod 30) :
    let readings := scheduleRecord 1 0 [3, 8] state
    (readings.1, readings.2 1 - 10 * readings.2 0 - 3 * readings.1) = state := by
  dsimp
  apply Prod.ext
  · rfl
  · simp [scheduleRecord, shiftEquiv, lagRecord, update_matrix_power, recurrenceCoefficient]
    ring

/-- The printed worked state has exactly the three reported readings. -/
theorem modulo30_worked_readings :
    let readings := scheduleRecord 1 0 [3, 8] ((7, 11) : ZMod 30 × ZMod 30)
    readings.1 = 7 ∧ readings.2 0 = 29 ∧ readings.2 1 = 22 := by
  decide

end Continuance.ScheduledRecovery
