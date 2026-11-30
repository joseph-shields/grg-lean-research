import Continuance.ScheduledRecovery.RecoveryControl

/-!
# Typed validation for exact recovery

The supplied Python `recover_exact` validates parameters, times, value count
and reading types in that order. This model covers ordinary integer values,
Boolean values (which Python rejects explicitly), and a tag for other scalar
values. Lists stand for already materialized finite sequences; Python object
iteration, `len` exceptions and arbitrary subclass behavior are separate.
-/

namespace Continuance.ScheduledRecovery

/-- The three scalar categories distinguished by the source's explicit
`isinstance(..., bool)` and `isinstance(..., int)` checks. -/
inductive SourceScalar where
  | integer : ℤ → SourceScalar
  | boolean : Bool → SourceScalar
  | other : SourceScalar
deriving DecidableEq, Repr

/-- Validation failures in the order used by `recover_exact`. -/
inductive RecoveryValidationError where
  | invalidModulus
  | invalidCoefficient
  | emptySchedule
  | invalidTime
  | repeatedTime
  | valueCount
  | invalidReading
deriving DecidableEq, Repr

/-- An integer at least `minimum`, excluding the separate Boolean tag. -/
def checkedNatural (minimum : ℕ) : SourceScalar → Option ℕ
  | .integer value =>
      if (minimum : ℤ) ≤ value then some value.toNat else none
  | .boolean _ => none
  | .other => none

/-- Validate each time from left to right, before checking distinctness. -/
def parseTimes : List SourceScalar → Except RecoveryValidationError (List ℕ)
  | [] => .ok []
  | value :: rest =>
      match checkedNatural 0 value with
      | none => .error .invalidTime
      | some time =>
          match parseTimes rest with
          | .error error => .error error
          | .ok times => .ok (time :: times)

/-- The nonempty and distinct-time checks surround the left-to-right scan. -/
def validateTimes (raw : List SourceScalar) :
    Except RecoveryValidationError (List ℕ) :=
  if raw.isEmpty then .error .emptySchedule
  else
    match parseTimes raw with
    | .error error => .error error
    | .ok times =>
        if times.Nodup then .ok times else .error .repeatedTime

/-- Python's `% q` for a positive modulus gives the canonical nonnegative
representative of any integer reading. -/
def normalizeReading (modulus : ℕ) (value : ℤ) : ℕ :=
  (value % (modulus : ℤ)).toNat

/-- Normalize integer readings from left to right; Boolean and other tagged
values are rejected at their first occurrence. -/
def parseReadings (modulus : ℕ) :
    List SourceScalar → Except RecoveryValidationError (List ℕ)
  | [] => .ok []
  | .integer value :: rest =>
      match parseReadings modulus rest with
      | .error error => .error error
      | .ok readings => .ok (normalizeReading modulus value :: readings)
  | .boolean _ :: _ => .error .invalidReading
  | .other :: _ => .error .invalidReading

/-- The validated finite-list data needed before sorting labelled readings.
The invariant theorem below establishes its numeric and length bounds. -/
structure ValidatedRecoveryRequest where
  modulus : ℕ
  coefficient : ℕ
  times : List ℕ
  readings : List ℕ
deriving Repr

/-- The source's validation order on finite lists of tagged scalar values. -/
def validateRecoveryRequest (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar) :
    Except RecoveryValidationError ValidatedRecoveryRequest :=
  match checkedNatural 2 rawModulus with
  | none => .error .invalidModulus
  | some modulus =>
      match checkedNatural 1 rawCoefficient with
      | none => .error .invalidCoefficient
      | some coefficient =>
          match validateTimes rawTimes with
          | .error error => .error error
          | .ok times =>
              if times.length != rawReadings.length then .error .valueCount
              else
                match parseReadings modulus rawReadings with
                | .error error => .error error
                | .ok readings => .ok ⟨modulus, coefficient, times, readings⟩

/-- A successful minimum check gives the bound used by all later stages. -/
theorem checked_natural_min (minimum : ℕ) (raw : SourceScalar) (value : ℕ)
    (accepted : checkedNatural minimum raw = some value) : minimum ≤ value := by
  cases raw with
  | integer integer =>
      simp only [checkedNatural] at accepted
      split_ifs at accepted with bound
      · cases accepted
        omega
  | boolean flag => simp [checkedNatural] at accepted
  | other => simp [checkedNatural] at accepted

/-- Python's `%` normalization produces a canonical residue for positive
moduli, even when the supplied integer is negative. -/
theorem normalize_reading_lt (modulus : ℕ) (positive : 0 < modulus)
    (value : ℤ) : normalizeReading modulus value < modulus := by
  unfold normalizeReading
  apply (Int.toNat_lt (Int.emod_nonneg value (by omega))).2
  exact Int.emod_lt_of_pos value (by omega)

/-- Canonical integer normalization represents exactly the original reading
in the modular ring used by the recovery proof. -/
theorem normalize_reading_zmod (modulus : ℕ) (positive : 0 < modulus)
    (value : ℤ) :
    (normalizeReading modulus value : ZMod modulus) = (value : ZMod modulus) := by
  have nonnegative : 0 ≤ value % (modulus : ℤ) :=
    Int.emod_nonneg value (by omega)
  calc
    (normalizeReading modulus value : ZMod modulus) =
        (((value % (modulus : ℤ)).toNat : ℤ) : ZMod modulus) := by
          simp only [normalizeReading, Int.cast_natCast]
    _ = ((value % (modulus : ℤ) : ℤ) : ZMod modulus) := by
      rw [Int.toNat_of_nonneg nonnegative]
    _ = (value : ZMod modulus) := ZMod.intCast_mod value modulus

/-- Parameter validation precedes every schedule or reading operation. -/
theorem invalid_modulus_first (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (invalid : checkedNatural 2 rawModulus = none) :
    validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .error .invalidModulus := by
  simp [validateRecoveryRequest, invalid]

/-- The coefficient check is second, even if the schedule is empty. -/
theorem invalid_coefficient_second (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar) (modulus : ℕ)
    (validModulus : checkedNatural 2 rawModulus = some modulus)
    (invalid : checkedNatural 1 rawCoefficient = none) :
    validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .error .invalidCoefficient := by
  simp [validateRecoveryRequest, validModulus, invalid]

/-- A nonempty valid-parameter request reports an empty acquisition schedule
before considering how many values were supplied. -/
theorem empty_schedule_before_values (rawModulus rawCoefficient : SourceScalar)
    (rawReadings : List SourceScalar) (modulus coefficient : ℕ)
    (validModulus : checkedNatural 2 rawModulus = some modulus)
    (validCoefficient : checkedNatural 1 rawCoefficient = some coefficient) :
    validateRecoveryRequest rawModulus rawCoefficient [] rawReadings =
      .error .emptySchedule := by
  simp [validateRecoveryRequest, validModulus, validCoefficient, validateTimes]

/-- Once times have passed, a count mismatch takes precedence over any bad
reading value. -/
theorem value_count_before_reading (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar) (modulus coefficient : ℕ)
    (times : List ℕ)
    (validModulus : checkedNatural 2 rawModulus = some modulus)
    (validCoefficient : checkedNatural 1 rawCoefficient = some coefficient)
    (validTimes : validateTimes rawTimes = .ok times)
    (wrongCount : times.length ≠ rawReadings.length) :
    validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .error .valueCount := by
  simp [validateRecoveryRequest, validModulus, validCoefficient,
    validTimes, wrongCount]

/-- The left-to-right time scan preserves the number of entries on success. -/
theorem parse_times_length (raw : List SourceScalar) (times : List ℕ)
    (accepted : parseTimes raw = .ok times) : times.length = raw.length := by
  induction raw generalizing times with
  | nil =>
      simp [parseTimes] at accepted
      cases accepted
      rfl
  | cons value rest induction_hypothesis =>
      cases parsed : checkedNatural 0 value with
      | none => simp [parseTimes, parsed] at accepted
      | some time =>
          cases tailResult : parseTimes rest with
          | error error => simp [parseTimes, parsed, tailResult] at accepted
          | ok tail =>
              simp [parseTimes, parsed, tailResult] at accepted
              cases accepted
              simp [induction_hypothesis tail tailResult]

/-- The reading scan preserves length and every normalized output lies in
`0,...,q-1` when `q` is positive. -/
theorem parse_readings_spec (modulus : ℕ) (positive : 0 < modulus)
    (raw : List SourceScalar) (readings : List ℕ)
    (accepted : parseReadings modulus raw = .ok readings) :
    readings.length = raw.length ∧ ∀ reading ∈ readings, reading < modulus := by
  induction raw generalizing readings with
  | nil =>
      simp [parseReadings] at accepted
      cases accepted
      simp
  | cons value rest induction_hypothesis =>
      cases value with
      | integer integer =>
          cases tailResult : parseReadings modulus rest with
          | error error => simp [parseReadings, tailResult] at accepted
          | ok tail =>
              simp [parseReadings, tailResult] at accepted
              cases accepted
              obtain ⟨tailLength, tailBound⟩ :=
                induction_hypothesis tail tailResult
              constructor
              · simp [tailLength]
              · intro reading member
                rcases List.mem_cons.mp member with rfl | inTail
                · exact normalize_reading_lt modulus positive integer
                · exact tailBound reading inTail
      | boolean flag => simp [parseReadings] at accepted
      | other => simp [parseReadings] at accepted

/-- On an all-integer list, normalization is exactly coordinatewise Python
floor-modulo arithmetic; no reading is rejected. -/
theorem parse_readings_integer_list (modulus : ℕ) (values : List ℤ) :
    parseReadings modulus (values.map SourceScalar.integer) =
      .ok (values.map (normalizeReading modulus)) := by
  induction values with
  | nil => rfl
  | cons value rest induction_hypothesis =>
      simp [parseReadings, induction_hypothesis]

/-- A successful schedule validation is nonempty, distinct, and has exactly
one parsed time for each source-list item. -/
theorem validate_times_spec (raw : List SourceScalar) (times : List ℕ)
    (accepted : validateTimes raw = .ok times) :
    times ≠ [] ∧ times.Nodup ∧ times.length = raw.length := by
  by_cases empty : raw.isEmpty
  · simp [validateTimes, empty] at accepted
  · cases parsed : parseTimes raw with
    | error error => simp [validateTimes, empty, parsed] at accepted
    | ok output =>
        by_cases distinct : output.Nodup
        · simp [validateTimes, empty, parsed, distinct] at accepted
          cases accepted
          have length := parse_times_length raw times parsed
          refine ⟨?_, distinct, length⟩
          intro zero
          have rawLength : raw.length = 0 := by simpa [zero] using length.symm
          have rawEmpty : raw = [] := List.length_eq_zero_iff.mp rawLength
          simp [rawEmpty] at empty
        · simp [validateTimes, empty, parsed, distinct] at accepted

/-- A schedule-validation error occurs before the source ever compares the
number or type of readings. -/
theorem schedule_error_before_values (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar) (modulus coefficient : ℕ)
    (validModulus : checkedNatural 2 rawModulus = some modulus)
    (validCoefficient : checkedNatural 1 rawCoefficient = some coefficient)
    (error : RecoveryValidationError)
    (badTimes : validateTimes rawTimes = .error error) :
    validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .error error := by
  simp [validateRecoveryRequest, validModulus, validCoefficient, badTimes]

/-- Only after the exact value count passes does the left-to-right reading
scan determine the next error. -/
theorem reading_error_after_count (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar) (modulus coefficient : ℕ)
    (times : List ℕ)
    (validModulus : checkedNatural 2 rawModulus = some modulus)
    (validCoefficient : checkedNatural 1 rawCoefficient = some coefficient)
    (validTimes : validateTimes rawTimes = .ok times)
    (correctCount : times.length = rawReadings.length)
    (badReading : parseReadings modulus rawReadings = .error .invalidReading) :
    validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .error .invalidReading := by
  simp [validateRecoveryRequest, validModulus, validCoefficient,
    validTimes, correctCount, badReading]

/-- Every successful request has the exact numeric, schedule, length and
canonical-reading invariants needed by the recovery theorem. -/
theorem validated_recovery_request_spec
    (rawModulus rawCoefficient : SourceScalar)
    (rawTimes rawReadings : List SourceScalar)
    (request : ValidatedRecoveryRequest)
    (accepted : validateRecoveryRequest rawModulus rawCoefficient rawTimes rawReadings =
      .ok request) :
    2 ≤ request.modulus ∧ 1 ≤ request.coefficient ∧
    request.times ≠ [] ∧ request.times.Nodup ∧
    request.times.length = rawTimes.length ∧
    request.readings.length = rawReadings.length ∧
    request.times.length = request.readings.length ∧
    ∀ reading ∈ request.readings, reading < request.modulus := by
  cases modulusResult : checkedNatural 2 rawModulus with
  | none => simp [validateRecoveryRequest, modulusResult] at accepted
  | some modulus =>
      cases coefficientResult : checkedNatural 1 rawCoefficient with
      | none =>
          simp [validateRecoveryRequest, modulusResult, coefficientResult] at accepted
      | some coefficient =>
          cases timeResult : validateTimes rawTimes with
          | error error =>
              simp [validateRecoveryRequest, modulusResult,
                coefficientResult, timeResult] at accepted
          | ok times =>
              by_cases count : times.length = rawReadings.length
              · cases readingResult : parseReadings modulus rawReadings with
                | error error =>
                    simp [validateRecoveryRequest, modulusResult,
                      coefficientResult, timeResult, count, readingResult] at accepted
                | ok readings =>
                    simp [validateRecoveryRequest, modulusResult,
                      coefficientResult, timeResult, count, readingResult] at accepted
                    cases accepted
                    have qBound := checked_natural_min 2 rawModulus modulus modulusResult
                    have kBound := checked_natural_min 1 rawCoefficient coefficient coefficientResult
                    obtain ⟨nonempty, distinct, timeLength⟩ :=
                      validate_times_spec rawTimes times timeResult
                    obtain ⟨readingLength, readingBound⟩ :=
                      parse_readings_spec modulus (by omega) rawReadings readings readingResult
                    exact ⟨qBound, kBound, nonempty, distinct, timeLength,
                      readingLength, count.trans readingLength.symm, readingBound⟩
              · simp [validateRecoveryRequest, modulusResult,
                  coefficientResult, timeResult, count] at accepted

/-- A list of ordinary nonnegative integer times is parsed exactly, with no
change of value or order. -/
theorem parse_times_natural_list (times : List ℕ) :
    parseTimes (times.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ))) =
      .ok times := by
  induction times with
  | nil => rfl
  | cons time rest induction_hypothesis =>
      simp only [List.map_cons, parseTimes]
      have first : checkedNatural 0 (SourceScalar.integer (time : ℤ)) = some time := by
        simp [checkedNatural]
      rw [first, induction_hypothesis]

/-- An invalid time after a valid integer prefix is the error returned by
the left-to-right scan, regardless of later entries. -/
theorem parse_times_first_bad (prior : List ℕ) (bad : SourceScalar)
    (suffix : List SourceScalar) (invalid : checkedNatural 0 bad = none) :
    parseTimes ((prior.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ))) ++ bad :: suffix) =
      .error .invalidTime := by
  induction prior with
  | nil => simp [parseTimes, invalid]
  | cons time rest induction_hypothesis =>
      simp [parseTimes, checkedNatural, induction_hypothesis]

/-- Even when earlier times repeat, an invalid time is reported before the
distinctness check, matching the source's two-stage order. -/
theorem invalid_time_before_distinctness (prior : List ℕ)
    (bad : SourceScalar) (suffix : List SourceScalar)
    (invalid : checkedNatural 0 bad = none) :
    validateTimes
      ((prior.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ))) ++
        bad :: suffix) = .error .invalidTime := by
  have nonempty :
      ((prior.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ))) ++
        bad :: suffix).isEmpty = false := by simp
  simp [validateTimes, nonempty, parse_times_first_bad prior bad suffix invalid]

/-- A Boolean reading after any ordinary-integer prefix is rejected at that
point, before any later reading is inspected. -/
theorem parse_readings_boolean_after_prefix (modulus : ℕ)
    (prior : List ℤ) (flag : Bool) (suffix : List SourceScalar) :
    parseReadings modulus
      ((prior.map SourceScalar.integer) ++ SourceScalar.boolean flag :: suffix) =
        .error .invalidReading := by
  induction prior with
  | nil => rfl
  | cons value rest induction_hypothesis =>
      simp [parseReadings, induction_hypothesis]

/-- The same first-error property holds for other noninteger scalar values. -/
theorem parse_readings_other_after_prefix (modulus : ℕ)
    (prior : List ℤ) (suffix : List SourceScalar) :
    parseReadings modulus
      ((prior.map SourceScalar.integer) ++ SourceScalar.other :: suffix) =
        .error .invalidReading := by
  induction prior with
  | nil => rfl
  | cons value rest induction_hypothesis =>
      simp [parseReadings, induction_hypothesis]

/-- Nonempty distinct natural times pass validation in the original order. -/
theorem validate_times_natural_list (times : List ℕ)
    (nonempty : times ≠ []) (distinct : times.Nodup) :
    validateTimes (times.map (fun (time : ℕ) =>
      SourceScalar.integer (time : ℤ))) = .ok times := by
  have rawNonempty :
      (times.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ))).isEmpty = false := by
    cases times with
    | nil => contradiction
    | cons time rest => rfl
  simp [validateTimes, rawNonempty, parse_times_natural_list, distinct]

/-- For ordinary integer-list requests satisfying the source's numerical and
schedule premises, the typed validator returns the canonical residues in the
same caller order. -/
theorem validate_recovery_integer_lists (modulus coefficient : ℕ)
    (times : List ℕ) (values : List ℤ)
    (modulusBound : 2 ≤ modulus) (coefficientBound : 1 ≤ coefficient)
    (nonempty : times ≠ []) (distinct : times.Nodup)
    (sameLength : times.length = values.length) :
    validateRecoveryRequest
      (.integer (modulus : ℤ)) (.integer (coefficient : ℤ))
      (times.map (fun (time : ℕ) => SourceScalar.integer (time : ℤ)))
      (values.map SourceScalar.integer) =
        .ok ⟨modulus, coefficient, times,
          values.map (normalizeReading modulus)⟩ := by
  have qCheck : checkedNatural 2 (.integer (modulus : ℤ)) = some modulus := by
    simp [checkedNatural, modulusBound]
  have kCheck : checkedNatural 1 (.integer (coefficient : ℤ)) = some coefficient := by
    simp [checkedNatural, coefficientBound]
  have timeCheck := validate_times_natural_list times nonempty distinct
  simp [validateRecoveryRequest, qCheck, kCheck, timeCheck,
    sameLength, parse_readings_integer_list]

/-- The validated caller-order residue list is the original integer word
viewed in the modular ring; this is the input expected by labelled replay. -/
theorem normalized_readings_zmod (modulus : ℕ) (positive : 0 < modulus)
    (values : List ℤ) :
    (values.map (normalizeReading modulus)).map
      (fun reading : ℕ => (reading : ZMod modulus)) =
        values.map (fun reading : ℤ => (reading : ZMod modulus)) := by
  induction values with
  | nil => rfl
  | cons value rest induction_hypothesis =>
      simp [normalize_reading_zmod modulus positive value, induction_hypothesis]

end Continuance.ScheduledRecovery
