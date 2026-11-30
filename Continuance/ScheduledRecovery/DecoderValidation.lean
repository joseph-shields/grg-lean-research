import Continuance.ScheduledRecovery.DecoderSourceBridge
import Continuance.ScheduledRecovery.RecoveryValidation

/-!
# PUB02 typed decoder input validation

This follows the source `decode` checks on already materialized finite lists of
tagged ordinary scalar inputs. The tag distinguishes Python-style integers,
Booleans, and other values. Arbitrary Python `Sequence`/subclass behaviour and
exact exception strings are outside this typed model.
-/

namespace Continuance.ScheduledRecovery

/-- Validation failures in the source's order, before its work-cap branch. -/
inductive DecoderValidationError where
  | invalidModulus
  | invalidCoefficient
  | invalidBudget
  | invalidWorkCap
  | schedule (error : RecoveryValidationError)
  | observationCount
  | invalidObservation
deriving DecidableEq, Repr

/-- Normalize present integer observations; `none` is a known erasure. -/
def parseDecoderObservations (modulus : ℕ) :
    List (Option SourceScalar) →
      Except DecoderValidationError (List (Option ℕ))
  | [] => .ok []
  | none :: rest =>
      match parseDecoderObservations modulus rest with
      | .error error => .error error
      | .ok parsed => .ok (none :: parsed)
  | some (.integer value) :: rest =>
      match parseDecoderObservations modulus rest with
      | .error error => .error error
      | .ok parsed => .ok (some (normalizeReading modulus value) :: parsed)
  | some (.boolean _) :: _ => .error .invalidObservation
  | some .other :: _ => .error .invalidObservation

/-- Successful normalization keeps exactly one optional value per input. -/
theorem parse_decoder_observations_length (modulus : ℕ)
    (raw : List (Option SourceScalar)) (parsed : List (Option ℕ))
    (accepted : parseDecoderObservations modulus raw = .ok parsed) :
    parsed.length = raw.length := by
  induction raw generalizing parsed with
  | nil =>
      simp [parseDecoderObservations] at accepted
      cases accepted
      rfl
  | cons head rest ih =>
      cases head with
      | none =>
          cases tailResult : parseDecoderObservations modulus rest with
          | error error => simp [parseDecoderObservations, tailResult] at accepted
          | ok tail =>
              simp [parseDecoderObservations, tailResult] at accepted
              cases accepted
              simp [ih tail tailResult]
      | some value =>
          cases value with
          | integer integer =>
              cases tailResult : parseDecoderObservations modulus rest with
              | error error => simp [parseDecoderObservations, tailResult] at accepted
              | ok tail =>
                  simp [parseDecoderObservations, tailResult] at accepted
                  cases accepted
                  simp [ih tail tailResult]
          | boolean flag => simp [parseDecoderObservations] at accepted
          | other => simp [parseDecoderObservations] at accepted

/-- Every present output is a canonical residue for a positive modulus. -/
theorem parse_decoder_observations_bound (modulus : ℕ) (positive : 0 < modulus)
    (raw : List (Option SourceScalar)) (parsed : List (Option ℕ))
    (accepted : parseDecoderObservations modulus raw = .ok parsed) :
    ∀ option ∈ parsed, ∀ value, option = some value → value < modulus := by
  induction raw generalizing parsed with
  | nil =>
      simp [parseDecoderObservations] at accepted
      cases accepted
      simp
  | cons head rest ih =>
      cases head with
      | none =>
          cases tailResult : parseDecoderObservations modulus rest with
          | error error => simp [parseDecoderObservations, tailResult] at accepted
          | ok tail =>
              simp [parseDecoderObservations, tailResult] at accepted
              cases accepted
              intro option member value same
              rcases List.mem_cons.mp member with rfl | inTail
              · cases same
              · exact ih tail tailResult option inTail value same
      | some scalar =>
          cases scalar with
          | integer integer =>
              cases tailResult : parseDecoderObservations modulus rest with
              | error error => simp [parseDecoderObservations, tailResult] at accepted
              | ok tail =>
                  simp [parseDecoderObservations, tailResult] at accepted
                  cases accepted
                  intro option member value same
                  rcases List.mem_cons.mp member with rfl | inTail
                  · cases same
                    exact normalize_reading_lt modulus positive integer
                  · exact ih tail tailResult option inTail value same
          | boolean flag => simp [parseDecoderObservations] at accepted
          | other => simp [parseDecoderObservations] at accepted

/-- All-integer optional words are normalized coordinatewise. -/
theorem parse_decoder_observations_integer_list (modulus : ℕ)
    (values : List (Option ℤ)) :
    parseDecoderObservations modulus
      (values.map (Option.map SourceScalar.integer)) =
    .ok (values.map (Option.map (normalizeReading modulus))) := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
      cases head <;> simp [parseDecoderObservations, ih]

/-- Package successful observation normalization with its proven invariants. -/
def parseDecoderObservationsChecked (modulus : ℕ) (positive : 0 < modulus)
    (raw : List (Option SourceScalar)) :
    Except DecoderValidationError
      {parsed : List (Option ℕ) // parsed.length = raw.length ∧
        ∀ option ∈ parsed, ∀ value,
          option = some value → value < modulus} :=
  match accepted : parseDecoderObservations modulus raw with
  | .error error => .error error
  | .ok parsed => .ok ⟨parsed,
      parse_decoder_observations_length modulus raw parsed accepted,
      parse_decoder_observations_bound modulus positive raw parsed accepted⟩

/-- Package successful time validation with its existing source-order proof. -/
def validateDecoderTimesChecked (raw : List SourceScalar) :
    Except RecoveryValidationError
      {times : List ℕ // times ≠ [] ∧ times.Nodup ∧ times.length = raw.length} :=
  match accepted : validateTimes raw with
  | .error error => .error error
  | .ok times => .ok ⟨times, validate_times_spec raw times accepted⟩

/-- The same integer check, carrying its lower-bound proof on success. -/
def checkedNaturalBounded (minimum : ℕ) (raw : SourceScalar) :
    Option {value : ℕ // minimum ≤ value} :=
  match checked : checkedNatural minimum raw with
  | none => none
  | some value => some ⟨value, checked_natural_min minimum raw value checked⟩

/-- Carrying a proof does not change the source integer check's value. -/
theorem checked_natural_bounded_value (minimum : ℕ) (raw : SourceScalar) :
    (checkedNaturalBounded minimum raw).map Subtype.val =
      checkedNatural minimum raw := by
  unfold checkedNaturalBounded
  split <;> simp_all

/-- A successful request carries every invariant needed by the typed decoder. -/
structure ValidatedDecoderRequest where
  modulus : ℕ
  coefficient : ℕ
  budget : ℕ
  maxStates : ℕ
  times : List ℕ
  observed : List (Option ℕ)
  modulusLower : 2 ≤ modulus
  coefficientLower : 1 ≤ coefficient
  capLower : 1 ≤ maxStates
  timesNonempty : times ≠ []
  timesNodup : times.Nodup
  sameLength : times.length = observed.length
  observedBound : ∀ option ∈ observed, ∀ value,
    option = some value → value < modulus

/-- The source's checks through residue normalization, before `q*q` cap. -/
def validateDecoderRequest (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar)) :
    Except DecoderValidationError ValidatedDecoderRequest :=
  match checkedNaturalBounded 2 rawModulus with
  | none => .error .invalidModulus
  | some checkedModulus =>
      let modulus := checkedModulus.val
      match checkedNaturalBounded 1 rawCoefficient with
      | none => .error .invalidCoefficient
      | some checkedCoefficient =>
          match checkedNatural 0 rawBudget with
          | none => .error .invalidBudget
          | some budget =>
              match checkedNaturalBounded 1 rawMaxStates with
              | none => .error .invalidWorkCap
              | some checkedCap =>
                  match validateDecoderTimesChecked rawTimes with
                  | .error error => .error (.schedule error)
                  | .ok checkedTimes =>
                      if count : checkedTimes.val.length = rawObserved.length then
                        match parseDecoderObservationsChecked modulus
                            (by have := checkedModulus.property; omega) rawObserved with
                        | .error error => .error error
                        | .ok checkedObserved =>
                            .ok {
                              modulus := modulus
                              coefficient := checkedCoefficient.val
                              budget := budget
                              maxStates := checkedCap.val
                              times := checkedTimes.val
                              observed := checkedObserved.val
                              modulusLower := checkedModulus.property
                              coefficientLower := checkedCoefficient.property
                              capLower := checkedCap.property
                              timesNonempty := checkedTimes.property.1
                              timesNodup := checkedTimes.property.2.1
                              sameLength := count.trans checkedObserved.property.1.symm
                              observedBound := checkedObserved.property.2
                            }
                      else .error .observationCount

/-- Modulus rejection wins over every later malformed input. -/
theorem decoder_invalid_modulus_first
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (invalid : checkedNaturalBounded 2 rawModulus = none) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .invalidModulus := by
  simp [validateDecoderRequest, invalid]

/-- Coefficient rejection precedes budgets, times and observations. -/
theorem decoder_invalid_coefficient_second
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (invalid : checkedNaturalBounded 1 rawCoefficient = none) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .invalidCoefficient := by
  simp [validateDecoderRequest, validModulus, invalid]

/-- A bad error budget is reported before the cap or schedule is examined. -/
theorem decoder_invalid_budget_third
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (checkedCoefficient : {value : ℕ // 1 ≤ value})
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (validCoefficient : checkedNaturalBounded 1 rawCoefficient = some checkedCoefficient)
    (invalid : checkedNatural 0 rawBudget = none) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .invalidBudget := by
  simp [validateDecoderRequest, validModulus, validCoefficient, invalid]

/-- A bad work cap is reported before any schedule or observation error. -/
theorem decoder_invalid_cap_fourth
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (checkedCoefficient : {value : ℕ // 1 ≤ value}) (budget : ℕ)
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (validCoefficient : checkedNaturalBounded 1 rawCoefficient = some checkedCoefficient)
    (validBudget : checkedNatural 0 rawBudget = some budget)
    (invalid : checkedNaturalBounded 1 rawMaxStates = none) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .invalidWorkCap := by
  simp [validateDecoderRequest, validModulus, validCoefficient, validBudget, invalid]

/-- Schedule validation precedes observation count and reading checks. -/
theorem decoder_schedule_error_before_observations
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (checkedCoefficient checkedCap : {value : ℕ // 1 ≤ value})
    (budget : ℕ) (error : RecoveryValidationError)
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (validCoefficient : checkedNaturalBounded 1 rawCoefficient = some checkedCoefficient)
    (validBudget : checkedNatural 0 rawBudget = some budget)
    (validCap : checkedNaturalBounded 1 rawMaxStates = some checkedCap)
    (invalidTimes : validateDecoderTimesChecked rawTimes = .error error) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error (.schedule error) := by
  simp [validateDecoderRequest, validModulus, validCoefficient, validBudget,
    validCap, invalidTimes]

/-- A count mismatch precedes normalization or type checking of observations. -/
theorem decoder_count_before_observations
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (checkedCoefficient checkedCap : {value : ℕ // 1 ≤ value})
    (checkedTimes : {times : List ℕ //
      times ≠ [] ∧ times.Nodup ∧ times.length = rawTimes.length})
    (budget : ℕ)
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (validCoefficient : checkedNaturalBounded 1 rawCoefficient = some checkedCoefficient)
    (validBudget : checkedNatural 0 rawBudget = some budget)
    (validCap : checkedNaturalBounded 1 rawMaxStates = some checkedCap)
    (validTimes : validateDecoderTimesChecked rawTimes = .ok checkedTimes)
    (wrongCount : checkedTimes.val.length ≠ rawObserved.length) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .observationCount := by
  simp [validateDecoderRequest, validModulus, validCoefficient, validBudget,
    validCap, validTimes, wrongCount]

/-- Only after count agreement is an invalid present reading reported. -/
theorem decoder_observation_error_after_count
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (checkedModulus : {value : ℕ // 2 ≤ value})
    (checkedCoefficient checkedCap : {value : ℕ // 1 ≤ value})
    (checkedTimes : {times : List ℕ //
      times ≠ [] ∧ times.Nodup ∧ times.length = rawTimes.length})
    (budget : ℕ) (positive : 0 < checkedModulus.val)
    (validModulus : checkedNaturalBounded 2 rawModulus = some checkedModulus)
    (validCoefficient : checkedNaturalBounded 1 rawCoefficient = some checkedCoefficient)
    (validBudget : checkedNatural 0 rawBudget = some budget)
    (validCap : checkedNaturalBounded 1 rawMaxStates = some checkedCap)
    (validTimes : validateDecoderTimesChecked rawTimes = .ok checkedTimes)
    (count : checkedTimes.val.length = rawObserved.length)
    (invalid : parseDecoderObservationsChecked checkedModulus.val positive
      rawObserved = .error .invalidObservation) :
    validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved = .error .invalidObservation := by
  simp [validateDecoderRequest, validModulus, validCoefficient, validBudget,
    validCap, validTimes, count, invalid]

/-- Every accepted request has the exact admitted-input invariants. -/
theorem validated_decoder_request_spec (request : ValidatedDecoderRequest) :
    2 ≤ request.modulus ∧ 1 ≤ request.coefficient ∧
      1 ≤ request.maxStates ∧ request.times ≠ [] ∧
      request.times.Nodup ∧ request.times.length = request.observed.length ∧
      ∀ option ∈ request.observed, ∀ value,
        option = some value → value < request.modulus := by
  exact ⟨request.modulusLower, request.coefficientLower,
    request.capLower, request.timesNonempty, request.timesNodup,
    request.sameLength, request.observedBound⟩

/-- Successful source times, retained in their original caller order. -/
def validatedDecoderTimes (request : ValidatedDecoderRequest) :
    Fin request.times.length → ℕ :=
  request.times.get

/-- Successful optional readings, cast to the modular ring by list index. -/
def validatedDecoderObserved (request : ValidatedDecoderRequest) :
    Fin request.times.length → Option (ZMod request.modulus) :=
  fun index =>
    (request.observed.get (Fin.cast request.sameLength index)).map
      (fun value => (value : ZMod request.modulus))

/-- Execute the previously proved source-shaped path on a validated request. -/
def runValidatedDecoder (request : ValidatedDecoderRequest) :
    CappedDecodeResult (Fin 2 → ZMod request.modulus) := by
  haveI : NeZero request.modulus := ⟨by have := request.modulusLower; omega⟩
  exact sourceCappedDecoder request.modulus request.coefficient
    (validatedDecoderTimes request) (validatedDecoderObserved request)
    request.budget request.maxStates

/-- The mathematical decoder for the same normalized labelled request. -/
noncomputable def validatedDamageDecode (request : ValidatedDecoderRequest) :
    FiniteDecodeResult (Fin 2 → ZMod request.modulus) := by
  haveI : NeZero request.modulus := ⟨by have := request.modulusLower; omega⟩
  exact finiteDamageDecode request.modulus request.coefficient
    (validatedDecoderTimes request) (sourceErased (validatedDecoderObserved request))
    (sourceReceived (validatedDecoderObserved request)) request.budget

/-- The source refuses a validated request whose cap is below `q²`. -/
theorem run_validated_decoder_refuses (request : ValidatedDecoderRequest)
    (small : request.maxStates < request.modulus * request.modulus) :
    runValidatedDecoder request = .workLimit := by
  have nz : NeZero request.modulus := ⟨by have := request.modulusLower; omega⟩
  unfold runValidatedDecoder
  exact @source_capped_decoder_refuses request.modulus request.coefficient nz
    request.times.length (validatedDecoderTimes request) (validatedDecoderObserved request)
    request.budget request.maxStates small

/-- At and above `q²`, the validated source path has the proved outcome. -/
theorem run_validated_decoder_decides (request : ValidatedDecoderRequest)
    (enough : request.modulus * request.modulus ≤ request.maxStates) :
    runValidatedDecoder request = .decision (validatedDamageDecode request) := by
  have nz : NeZero request.modulus := ⟨by have := request.modulusLower; omega⟩
  unfold runValidatedDecoder validatedDamageDecode
  exact @source_capped_decoder_decides request.modulus request.coefficient nz
    request.times.length (validatedDecoderTimes request) (validatedDecoderObserved request)
    request.budget request.maxStates enough

/-- Observable typed outcomes, using canonical natural coordinates on success. -/
inductive SourceDecodeOutcome where
  | invalid (error : DecoderValidationError)
  | workLimit
  | inconsistent
  | ambiguous
  | unique (first second : ℕ)
deriving DecidableEq, Repr

/-- Present a mathematical decoder decision as the source's three categories. -/
def presentDecoderResult {modulus : ℕ}
    (result : FiniteDecodeResult (Fin 2 → ZMod modulus)) : SourceDecodeOutcome :=
  match result with
  | .inconsistent => .inconsistent
  | .ambiguous => .ambiguous
  | .unique state => .unique (state 0).val (state 1).val

/-- Present the pre-search cap and search decision together. -/
def presentCappedDecoder {modulus : ℕ}
    (result : CappedDecodeResult (Fin 2 → ZMod modulus)) : SourceDecodeOutcome :=
  match result with
  | .workLimit => .workLimit
  | .decision decision => presentDecoderResult decision

/-- Executable source-order path for already materialized tagged finite lists. -/
def runRawDecoder (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar)) :
    SourceDecodeOutcome :=
  match validateDecoderRequest rawModulus rawCoefficient rawBudget rawMaxStates
      rawTimes rawObserved with
  | .error error => .invalid error
  | .ok request => presentCappedDecoder (runValidatedDecoder request)

/-- An input-validation error is returned before the cap or state scan. -/
theorem run_raw_decoder_invalid
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (error : DecoderValidationError)
    (invalid : validateDecoderRequest rawModulus rawCoefficient rawBudget
      rawMaxStates rawTimes rawObserved = .error error) :
    runRawDecoder rawModulus rawCoefficient rawBudget rawMaxStates rawTimes
      rawObserved = .invalid error := by
  simp [runRawDecoder, invalid]

/-- Successful validation exposes exactly the checked cap and scan result. -/
theorem run_raw_decoder_accepted
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (request : ValidatedDecoderRequest)
    (accepted : validateDecoderRequest rawModulus rawCoefficient rawBudget
      rawMaxStates rawTimes rawObserved = .ok request) :
    runRawDecoder rawModulus rawCoefficient rawBudget rawMaxStates rawTimes
      rawObserved = presentCappedDecoder (runValidatedDecoder request) := by
  simp [runRawDecoder, accepted]

/-- After accepted inputs, an insufficient cap is the work-limit outcome. -/
theorem run_raw_decoder_work_limit
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (request : ValidatedDecoderRequest)
    (accepted : validateDecoderRequest rawModulus rawCoefficient rawBudget
      rawMaxStates rawTimes rawObserved = .ok request)
    (small : request.maxStates < request.modulus * request.modulus) :
    runRawDecoder rawModulus rawCoefficient rawBudget rawMaxStates rawTimes
      rawObserved = .workLimit := by
  rw [run_raw_decoder_accepted _ _ _ _ _ _ request accepted,
    run_validated_decoder_refuses request small]
  rfl

/-- After accepted inputs and an adequate cap, the observable result is the
proved finite damage-decoder decision with canonical coordinates. -/
theorem run_raw_decoder_decides
    (rawModulus rawCoefficient rawBudget rawMaxStates : SourceScalar)
    (rawTimes : List SourceScalar) (rawObserved : List (Option SourceScalar))
    (request : ValidatedDecoderRequest)
    (accepted : validateDecoderRequest rawModulus rawCoefficient rawBudget
      rawMaxStates rawTimes rawObserved = .ok request)
    (enough : request.modulus * request.modulus ≤ request.maxStates) :
    runRawDecoder rawModulus rawCoefficient rawBudget rawMaxStates rawTimes
      rawObserved = presentDecoderResult (validatedDamageDecode request) := by
  rw [run_raw_decoder_accepted _ _ _ _ _ _ request accepted,
    run_validated_decoder_decides request enough]
  rfl

end Continuance.ScheduledRecovery
