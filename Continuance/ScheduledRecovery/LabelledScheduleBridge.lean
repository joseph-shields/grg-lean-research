import Continuance.ScheduledRecovery.RecordOrder
import Continuance.ScheduledRecovery.RecoveryValidation

/-!
# From sorted labelled pairs to the scheduled record

The source sorts complete `(time, reading)` pairs, chooses the earliest pair,
and passes the remaining nonnegative lags to the inverse. This file proves
that that representation has exactly the same fitting predicate as the
existing `scheduleRecord` map.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- Relative lags from the first sorted acquisition. -/
def lagsFromLabelled {R : Type*} (firstTime : ℕ)
    (rest : List (ℕ × R)) : List ℕ :=
  rest.map (fun entry => entry.1 - firstTime)

/-- The first value followed by the later values in finite-index form. -/
def recordFromLabelled {R : Type*} (first : ℕ × R)
    (rest : List (ℕ × R)) : R × (Fin (lagsFromLabelled first.1 rest).length → R) :=
  (first.2, fun index =>
    (rest.get (Fin.cast (by simp [lagsFromLabelled]) index)).2)

/-- Every later lag points to exactly the time of its labelled pair. -/
theorem labelled_lag_get {R : Type*} (firstTime : ℕ)
    (rest : List (ℕ × R))
    (index : Fin (lagsFromLabelled firstTime rest).length) :
    (lagsFromLabelled firstTime rest).get index =
      (rest.get (Fin.cast (by simp [lagsFromLabelled]) index)).1 - firstTime := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp [lagsFromLabelled]
  rfl

/-- Fitting a nonempty labelled list means fitting its head and each indexed
tail entry. -/
theorem fits_labelled_cons_iff_get {R : Type*} [CommRing R]
    (coefficient : R) (state : R × R)
    (first : ℕ × R) (rest : List (ℕ × R)) :
    fitsLabelledRecord coefficient state (first :: rest) ↔
      readingAt coefficient state first.1 = first.2 ∧
        ∀ index : Fin rest.length,
          readingAt coefficient state (rest.get index).1 = (rest.get index).2 := by
  constructor
  · intro fits
    refine ⟨fits first (by simp), ?_⟩
    intro index
    exact fits (rest.get index) (by simp)
  · rintro ⟨firstFits, restFits⟩ entry member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact firstFits
    · obtain ⟨index, rfl⟩ := List.mem_iff_get.mp inRest
      exact restFits index

/-- If the first time is no later than every tail time, fitting the complete
labelled list is equivalent to equality with the scheduled finite record. -/
theorem fits_labelled_iff_schedule_record {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (state : ZMod modulus × ZMod modulus)
    (first : ℕ × ZMod modulus) (rest : List (ℕ × ZMod modulus))
    (earliest : ∀ entry ∈ rest, first.1 ≤ entry.1) :
    fitsLabelledRecord (coefficient : ZMod modulus) state (first :: rest) ↔
      scheduleRecord coefficient first.1 (lagsFromLabelled first.1 rest) state =
        recordFromLabelled first rest := by
  rw [fits_labelled_cons_iff_get]
  constructor
  · rintro ⟨firstFits, restFits⟩
    apply Prod.ext
    · simpa only [recordFromLabelled, schedule_first_reading, readingAt] using firstFits
    · funext index
      let tailIndex : Fin rest.length :=
        Fin.cast (by simp [lagsFromLabelled]) index
      have timeBound : first.1 ≤ (rest.get tailIndex).1 :=
        earliest _ (List.get_mem rest tailIndex)
      have absoluteTime :
          (lagsFromLabelled first.1 rest).get index + first.1 =
            (rest.get tailIndex).1 := by
        rw [labelled_lag_get]
        exact Nat.sub_add_cancel timeBound
      simpa only [recordFromLabelled, schedule_later_reading, readingAt,
        absoluteTime] using restFits tailIndex
  · intro equal
    have firstEqual := congrArg Prod.fst equal
    have laterEqual := congrArg Prod.snd equal
    refine ⟨?_, ?_⟩
    · simpa only [recordFromLabelled, schedule_first_reading, readingAt] using firstEqual
    · intro tailIndex
      let index : Fin (lagsFromLabelled first.1 rest).length :=
        Fin.cast (by simp [lagsFromLabelled]) tailIndex
      have timeBound : first.1 ≤ (rest.get tailIndex).1 :=
        earliest _ (List.get_mem rest tailIndex)
      have absoluteTime :
          (lagsFromLabelled first.1 rest).get index + first.1 =
            (rest.get tailIndex).1 := by
        rw [labelled_lag_get]
        exact Nat.sub_add_cancel timeBound
      have atIndex := congrFun laterEqual index
      have restored :
          (Fin.cast (by simp [lagsFromLabelled]) index : Fin rest.length) =
            tailIndex := by
        apply Fin.ext
        rfl
      simpa only [recordFromLabelled, schedule_later_reading, readingAt,
        absoluteTime, restored] using atIndex

/-- The first pair of the time-sorted source list has the earliest time;
the later lags are therefore nonnegative differences. -/
theorem sorted_labelled_first_le_tail {R : Type*}
    (entries : List (ℕ × R)) (first : ℕ × R)
    (rest : List (ℕ × R))
    (sorted : entries.mergeSort (fun left right => left.1 ≤ right.1) =
      first :: rest) :
    ∀ entry ∈ rest, first.1 ≤ entry.1 := by
  have trans : ∀ a b c : ℕ × R,
      decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
        decide (a.1 ≤ c.1) = true := by
    intro a b c firstLe secondLe
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true firstLe)
      (of_decide_eq_true secondLe))
  have total : ∀ a b : ℕ × R,
      (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b
    simp [Nat.le_total]
  have ordered := List.pairwise_mergeSort trans total entries
  rw [sorted] at ordered
  intro entry member
  exact of_decide_eq_true ((List.pairwise_cons.mp ordered).1 entry member)

/-- A nonempty caller schedule with one value per time still has a first
labelled pair after sorting. -/
theorem sorted_labelled_nonempty {R : Type*}
    (times : List ℕ) (values : List R)
    (nonempty : times ≠ []) (lengths : times.length = values.length) :
    ∃ (first : ℕ × R) (rest : List (ℕ × R)),
      (times.zip values).mergeSort (fun left right => left.1 ≤ right.1) =
        first :: rest := by
  have zipped : times.zip values ≠ [] := by
    cases times with
    | nil => contradiction
    | cons firstTime tailTimes =>
        cases values with
        | nil => simp at lengths
        | cons firstValue tailValues => simp
  have sortedNonempty :
      (times.zip values).mergeSort (fun left right => left.1 ≤ right.1) ≠ [] := by
    intro empty
    have sameLength :=
      (List.mergeSort_perm (times.zip values)
        (fun left right => left.1 ≤ right.1)).length_eq
    rw [empty] at sameLength
    have zipEmpty : times.zip values = [] := List.length_eq_zero_iff.mp (by simpa using sameLength.symm)
    exact zipped zipEmpty
  cases sortedList : (times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) with
  | nil => exact False.elim (sortedNonempty sortedList)
  | cons first rest => exact ⟨first, rest, rfl⟩

/-- For a sorted nonempty zipped word, the source's scheduled-record
comparison is exactly replay in the caller's original acquisition order. -/
theorem sorted_labelled_schedule_iff_caller_replay {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ) (values : List (ZMod modulus))
    (lengths : times.length = values.length)
    (first : ℕ × ZMod modulus) (rest : List (ℕ × ZMod modulus))
    (sorted : (times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) = first :: rest)
    (state : ZMod modulus × ZMod modulus) :
    scheduleRecord coefficient first.1 (lagsFromLabelled first.1 rest) state =
        recordFromLabelled first rest ↔
      times.map (readingAt (coefficient : ZMod modulus) state) = values := by
  have earliest := sorted_labelled_first_le_tail (times.zip values) first rest sorted
  rw [← fits_labelled_iff_schedule_record coefficient state first rest earliest]
  simpa only [sorted] using
    sorted_labelled_record_iff_original_replay
      (coefficient : ZMod modulus) state times values lengths

/-- An attained caller-order word returns its generating state through the
source-style sorted scheduled outcome. -/
theorem sorted_outcome_attained {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ) (values : List (ZMod modulus))
    (lengths : times.length = values.length)
    (first : ℕ × ZMod modulus) (rest : List (ℕ × ZMod modulus))
    (sorted : (times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) = first :: rest)
    (recoverable : commonDivisor modulus
      (lagWeights coefficient (lagsFromLabelled first.1 rest)) = 1)
    (state : ZMod modulus × ZMod modulus)
    (replay : times.map (readingAt (coefficient : ZMod modulus) state) = values) :
    sourceScheduledOutcome coefficient first.1 (lagsFromLabelled first.1 rest)
      (recordFromLabelled first rest) = ExactRecoveryOutcome.recovered state := by
  have scheduled := (sorted_labelled_schedule_iff_caller_replay
    coefficient times values lengths first rest sorted state).mpr replay
  rw [← scheduled]
  exact source_scheduled_outcome_attained coefficient first.1
    (lagsFromLabelled first.1 rest) recoverable state

/-- A gcd-one caller-order word that no state emits is rejected after full
replay, independently of the order in which times were supplied. -/
theorem sorted_outcome_inconsistent {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ) (values : List (ZMod modulus))
    (lengths : times.length = values.length)
    (first : ℕ × ZMod modulus) (rest : List (ℕ × ZMod modulus))
    (sorted : (times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) = first :: rest)
    (recoverable : commonDivisor modulus
      (lagWeights coefficient (lagsFromLabelled first.1 rest)) = 1)
    (unattained : ¬ ∃ state : ZMod modulus × ZMod modulus,
      times.map (readingAt (coefficient : ZMod modulus) state) = values) :
    sourceScheduledOutcome coefficient first.1 (lagsFromLabelled first.1 rest)
      (recordFromLabelled first rest) = ExactRecoveryOutcome.inconsistent := by
  have noSchedule : ¬ ∃ state : ZMod modulus × ZMod modulus,
      scheduleRecord coefficient first.1 (lagsFromLabelled first.1 rest) state =
        recordFromLabelled first rest := by
    rintro ⟨state, fits⟩
    exact unattained ⟨state,
      (sorted_labelled_schedule_iff_caller_replay
        coefficient times values lengths first rest sorted state).mp fits⟩
  exact source_scheduled_outcome_inconsistent coefficient first.1
    (lagsFromLabelled first.1 rest) recoverable _ noSchedule

/-- For a nonunit schedule the ambiguity branch precedes any question of
caller-order consistency. -/
theorem sorted_outcome_ambiguous {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (first : ℕ × ZMod modulus)
    (rest : List (ℕ × ZMod modulus))
    (ambiguous : commonDivisor modulus
      (lagWeights coefficient (lagsFromLabelled first.1 rest)) ≠ 1) :
    sourceScheduledOutcome coefficient first.1 (lagsFromLabelled first.1 rest)
      (recordFromLabelled first rest) = ExactRecoveryOutcome.ambiguous := by
  exact source_scheduled_outcome_ambiguous coefficient first.1
    (lagsFromLabelled first.1 rest) _ ambiguous

/-- Every state returned for the sorted word reproduces the readings in the
caller's original acquisition order. -/
theorem sorted_outcome_recovered_replays {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ) (values : List (ZMod modulus))
    (lengths : times.length = values.length)
    (first : ℕ × ZMod modulus) (rest : List (ℕ × ZMod modulus))
    (sorted : (times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) = first :: rest)
    (state : ZMod modulus × ZMod modulus)
    (returned : sourceScheduledOutcome coefficient first.1
      (lagsFromLabelled first.1 rest) (recordFromLabelled first rest) =
        ExactRecoveryOutcome.recovered state) :
    times.map (readingAt (coefficient : ZMod modulus) state) = values := by
  have scheduled := (source_scheduled_outcome_recovered_sound
    coefficient first.1 (lagsFromLabelled first.1 rest)
    (recordFromLabelled first rest) state returned).2
  exact (sorted_labelled_schedule_iff_caller_replay
    coefficient times values lengths first rest sorted state).mp scheduled

/-- Every successfully validated finite-list request supplies the nonempty
sorted labelled word required by the scheduled inverse. The values are cast
from the validator's canonical residues. -/
theorem validated_request_sorted_pairs
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request) :
    ∃ (first : ℕ × ZMod request.modulus)
      (rest : List (ℕ × ZMod request.modulus)),
      (request.times.zip
        (request.readings.map (fun reading : ℕ =>
          (reading : ZMod request.modulus)))).mergeSort
            (fun left right => left.1 ≤ right.1) = first :: rest := by
  obtain ⟨_, _, nonempty, _, _, _, lengths, _⟩ :=
    validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted
  exact sorted_labelled_nonempty request.times
    (request.readings.map (fun reading : ℕ =>
      (reading : ZMod request.modulus))) nonempty (by simpa using lengths)

/-- A state returned for a successfully validated request reproduces the
canonical readings in the caller's original order. -/
theorem validated_outcome_recovered_replays
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    [NeZero request.modulus]
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request)
    (first : ℕ × ZMod request.modulus)
    (rest : List (ℕ × ZMod request.modulus))
    (sorted : (request.times.zip
      (request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)))).mergeSort
          (fun left right => left.1 ≤ right.1) = first :: rest)
    (state : ZMod request.modulus × ZMod request.modulus)
    (returned : sourceScheduledOutcome request.coefficient first.1
      (lagsFromLabelled first.1 rest) (recordFromLabelled first rest) =
        ExactRecoveryOutcome.recovered state) :
    request.times.map
        (readingAt (request.coefficient : ZMod request.modulus) state) =
      request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)) := by
  have lengths := (validated_recovery_request_spec rawModulus rawCoefficient
    rawTimes rawReadings request accepted).2.2.2.2.2.2.1
  exact sorted_outcome_recovered_replays request.coefficient request.times
    (request.readings.map (fun reading : ℕ =>
      (reading : ZMod request.modulus))) (by simpa using lengths)
    first rest sorted state returned

/-- The complete typed post-validation path: sort the canonical labelled
word, use the earliest time and later lags, then run the concrete three-way
scheduled outcome. `none` makes the function total on manually constructed
empty requests; successful validation rules it out below. -/
def runValidatedScheduledOutcome (request : ValidatedRecoveryRequest)
    (modulusBound : 2 ≤ request.modulus) :
    Option (ExactRecoveryOutcome
      (ZMod request.modulus × ZMod request.modulus)) :=
  letI : NeZero request.modulus := ⟨by omega⟩
  let values := request.readings.map (fun reading : ℕ =>
    (reading : ZMod request.modulus))
  match (request.times.zip values).mergeSort
      (fun left right => left.1 ≤ right.1) with
  | [] => none
  | first :: rest =>
      some (sourceScheduledOutcome request.coefficient first.1
        (lagsFromLabelled first.1 rest) (recordFromLabelled first rest))

/-- A successfully validated request always reaches the recovery branch;
sorting cannot erase its nonempty labelled word. -/
theorem validated_run_has_outcome
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request) :
    ∃ outcome, runValidatedScheduledOutcome request
      (validated_recovery_request_spec rawModulus rawCoefficient
        rawTimes rawReadings request accepted).1 = some outcome := by
  obtain ⟨first, rest, sorted⟩ :=
    validated_request_sorted_pairs rawModulus rawCoefficient
      rawTimes rawReadings request accepted
  have positive : NeZero request.modulus := ⟨by
    have bound := (validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted).1
    omega⟩
  refine ⟨sourceScheduledOutcome request.coefficient first.1
    (lagsFromLabelled first.1 rest) (recordFromLabelled first rest), ?_⟩
  simp [runValidatedScheduledOutcome, sorted]

/-- Any state returned by the typed end-to-end validator/sorter/recovery
pipeline emits the canonical readings in the caller's original order. -/
theorem validated_run_recovered_replays
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request)
    (state : ZMod request.modulus × ZMod request.modulus)
    (returned : runValidatedScheduledOutcome request
      (validated_recovery_request_spec rawModulus rawCoefficient
        rawTimes rawReadings request accepted).1 =
          some (ExactRecoveryOutcome.recovered state)) :
    request.times.map
        (readingAt (request.coefficient : ZMod request.modulus) state) =
      request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)) := by
  obtain ⟨first, rest, sorted⟩ :=
    validated_request_sorted_pairs rawModulus rawCoefficient
      rawTimes rawReadings request accepted
  have positive : NeZero request.modulus := ⟨by
    have bound := (validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted).1
    omega⟩
  have scheduled : sourceScheduledOutcome request.coefficient first.1
      (lagsFromLabelled first.1 rest) (recordFromLabelled first rest) =
        ExactRecoveryOutcome.recovered state := by
    simpa [runValidatedScheduledOutcome, sorted] using returned
  exact validated_outcome_recovered_replays rawModulus rawCoefficient
    rawTimes rawReadings request accepted first rest sorted state scheduled

/-- On a validated word, the typed runner reports ambiguity for a nonunit
lag gcd before considering whether the word is attainable. -/
theorem validated_run_ambiguous
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request)
    (first : ℕ × ZMod request.modulus)
    (rest : List (ℕ × ZMod request.modulus))
    (sorted : (request.times.zip
      (request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)))).mergeSort
          (fun left right => left.1 ≤ right.1) = first :: rest)
    (ambiguous : commonDivisor request.modulus
      (lagWeights request.coefficient (lagsFromLabelled first.1 rest)) ≠ 1) :
    runValidatedScheduledOutcome request
      (validated_recovery_request_spec rawModulus rawCoefficient
        rawTimes rawReadings request accepted).1 =
          some ExactRecoveryOutcome.ambiguous := by
  have positive : NeZero request.modulus := ⟨by
    have bound := (validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted).1
    omega⟩
  simp [runValidatedScheduledOutcome, sorted,
    sorted_outcome_ambiguous request.coefficient first rest ambiguous]

/-- On a validated gcd-one word that a state emits, the typed runner returns
that state, even if the caller supplied the times out of order. -/
theorem validated_run_attained
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request)
    (first : ℕ × ZMod request.modulus)
    (rest : List (ℕ × ZMod request.modulus))
    (sorted : (request.times.zip
      (request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)))).mergeSort
          (fun left right => left.1 ≤ right.1) = first :: rest)
    (recoverable : commonDivisor request.modulus
      (lagWeights request.coefficient (lagsFromLabelled first.1 rest)) = 1)
    (state : ZMod request.modulus × ZMod request.modulus)
    (replay : request.times.map
        (readingAt (request.coefficient : ZMod request.modulus) state) =
      request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus))) :
    runValidatedScheduledOutcome request
      (validated_recovery_request_spec rawModulus rawCoefficient
        rawTimes rawReadings request accepted).1 =
          some (ExactRecoveryOutcome.recovered state) := by
  have positive : NeZero request.modulus := ⟨by
    have bound := (validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted).1
    omega⟩
  have lengths := (validated_recovery_request_spec rawModulus rawCoefficient
    rawTimes rawReadings request accepted).2.2.2.2.2.2.1
  have recovered := sorted_outcome_attained request.coefficient request.times
    (request.readings.map (fun reading : ℕ =>
      (reading : ZMod request.modulus))) (by simpa using lengths)
    first rest sorted recoverable state replay
  simpa [runValidatedScheduledOutcome, sorted] using congrArg some recovered

/-- On a validated gcd-one word emitted by no state, the typed runner
reports inconsistency after its full-record replay. -/
theorem validated_run_inconsistent
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient
      rawTimes rawReadings = .ok request)
    (first : ℕ × ZMod request.modulus)
    (rest : List (ℕ × ZMod request.modulus))
    (sorted : (request.times.zip
      (request.readings.map (fun reading : ℕ =>
        (reading : ZMod request.modulus)))).mergeSort
          (fun left right => left.1 ≤ right.1) = first :: rest)
    (recoverable : commonDivisor request.modulus
      (lagWeights request.coefficient (lagsFromLabelled first.1 rest)) = 1)
    (unattained : ¬ ∃ state : ZMod request.modulus × ZMod request.modulus,
      request.times.map
        (readingAt (request.coefficient : ZMod request.modulus) state) =
          request.readings.map (fun reading : ℕ =>
            (reading : ZMod request.modulus))) :
    runValidatedScheduledOutcome request
      (validated_recovery_request_spec rawModulus rawCoefficient
        rawTimes rawReadings request accepted).1 =
          some ExactRecoveryOutcome.inconsistent := by
  have positive : NeZero request.modulus := ⟨by
    have bound := (validated_recovery_request_spec rawModulus rawCoefficient
      rawTimes rawReadings request accepted).1
    omega⟩
  have lengths := (validated_recovery_request_spec rawModulus rawCoefficient
    rawTimes rawReadings request accepted).2.2.2.2.2.2.1
  have inconsistent := sorted_outcome_inconsistent request.coefficient request.times
    (request.readings.map (fun reading : ℕ =>
      (reading : ZMod request.modulus))) (by simpa using lengths)
    first rest sorted recoverable unattained
  simpa [runValidatedScheduledOutcome, sorted] using congrArg some inconsistent

end Continuance.ScheduledRecovery
