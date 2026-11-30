import Continuance.ScheduledRecovery.Damage

/-!
# Finite decoder contract for PUB02

This is the mathematical three-outcome contract of exhaustive search. The
reference Python implementation and its input validation are audited
separately; this file does not formalize Python semantics.
-/

namespace Continuance.ScheduledRecovery

/-- Exactly the states admitted by a decidable received-word predicate. -/
def fittingStates {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) : Finset State :=
  Finset.univ.filter (fun state => fits state)

/-- The three observable outcomes of an exhaustive finite decoder. -/
inductive FiniteDecodeResult (State : Type*) where
  | inconsistent
  | unique (state : State)
  | ambiguous
deriving DecidableEq

/-- Classify the entire finite candidate set by its number of fitting states. -/
noncomputable def finiteDecode {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) : FiniteDecodeResult State :=
  match (fittingStates fits).toList with
  | [] => .inconsistent
  | [state] => .unique state
  | _ :: _ :: _ => .ambiguous

/-- A returned candidate really fits the supplied predicate. -/
theorem finiteDecode_unique_sound {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) (state : State)
    (returned : finiteDecode fits = .unique state) : fits state = true := by
  cases hlist : (fittingStates fits).toList with
  | nil => simp [finiteDecode, hlist] at returned
  | cons head tail =>
      cases tail with
      | nil =>
          have head_mem : head ∈ fittingStates fits := by
            have : head ∈ (fittingStates fits).toList := by rw [hlist]; simp
            simpa using this
          have head_fits : fits head = true := (Finset.mem_filter.mp head_mem).2
          have same : head = state := by simpa [finiteDecode, hlist] using returned
          simpa [same] using head_fits
      | cons second rest => simp [finiteDecode, hlist] at returned

/-- If exactly one state fits, the finite decision returns that state. -/
theorem finiteDecode_unique_complete {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) (state : State) (admitted : fits state = true)
    (only : ∀ candidate, fits candidate = true → candidate = state) :
    finiteDecode fits = .unique state := by
  have singleton : fittingStates fits = {state} := by
    ext candidate
    constructor
    · intro member
      simp only [Finset.mem_singleton]
      exact only candidate (Finset.mem_filter.mp member).2
    · intro member
      have same : candidate = state := Finset.mem_singleton.mp member
      subst candidate
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, admitted⟩
  simp [finiteDecode, singleton]

/-- A successful singleton result excludes every other fitting state. -/
theorem finiteDecode_unique_only {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) (state : State)
    (returned : finiteDecode fits = .unique state) :
    ∀ candidate, fits candidate = true → candidate = state := by
  intro candidate admitted
  have member : candidate ∈ fittingStates fits :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, admitted⟩
  have listed : candidate ∈ (fittingStates fits).toList := by simpa using member
  cases hlist : (fittingStates fits).toList with
  | nil => simp [hlist] at listed
  | cons head tail =>
      cases tail with
      | nil =>
          have same : head = state := by simpa [finiteDecode, hlist] using returned
          simpa [hlist, same] using listed
      | cons second rest => simp [finiteDecode, hlist] at returned

/-- The inconsistent outcome is equivalent to there being no fitting state. -/
theorem finiteDecode_inconsistent_iff {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) :
    finiteDecode fits = .inconsistent ↔ ∀ state, fits state = false := by
  constructor
  · intro result state
    by_contra not_false
    have admitted : fits state = true := by cases h : fits state <;> simp_all
    have member : state ∈ fittingStates fits :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, admitted⟩
    have listed : state ∈ (fittingStates fits).toList := by simpa using member
    cases hlist : (fittingStates fits).toList with
    | nil => simp [hlist] at listed
    | cons head tail =>
        cases tail with
        | nil => simp [finiteDecode, hlist] at result
        | cons second rest => simp [finiteDecode, hlist] at result
  · intro none
    have empty : fittingStates fits = ∅ := by
      ext state
      simp [fittingStates, none state]
    simp [finiteDecode, empty]

/-- Ambiguity occurs exactly when two distinct states fit. -/
theorem finiteDecode_ambiguous_iff {State : Type*} [Fintype State] [DecidableEq State]
    (fits : State → Bool) :
    finiteDecode fits = .ambiguous ↔
      ∃ first second, first ≠ second ∧
        fits first = true ∧ fits second = true := by
  constructor
  · intro result
    cases hlist : (fittingStates fits).toList with
    | nil => simp [finiteDecode, hlist] at result
    | cons first tail =>
        cases tail with
        | nil => simp [finiteDecode, hlist] at result
        | cons second rest =>
            have nodup : (first :: second :: rest).Nodup := by
              simpa [hlist] using (Finset.nodup_toList (fittingStates fits))
            have distinct : first ≠ second := by
              intro same
              have absent : first ∉ second :: rest := (List.nodup_cons.mp nodup).1
              exact absent (by simp [same])
            have first_mem : first ∈ fittingStates fits := by
              have : first ∈ (fittingStates fits).toList := by rw [hlist]; simp
              simpa using this
            have second_mem : second ∈ fittingStates fits := by
              have : second ∈ (fittingStates fits).toList := by rw [hlist]; simp
              simpa using this
            exact ⟨first, second, distinct,
              (Finset.mem_filter.mp first_mem).2,
              (Finset.mem_filter.mp second_mem).2⟩
  · rintro ⟨first, second, distinct, first_fits, second_fits⟩
    cases result : finiteDecode fits with
    | inconsistent =>
        have none := (finiteDecode_inconsistent_iff fits).mp result
        simp [none first] at first_fits
    | unique state =>
        have only := finiteDecode_unique_only fits state result
        exact False.elim (distinct ((only first first_fits).trans
          (only second second_fits).symm))
    | ambiguous => rfl

/-- Apply the finite three-outcome contract to the paper's labelled records. -/
noncomputable def finiteDamageDecode {Index : Type*} [Fintype Index] [DecidableEq Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ)
    (erased : Finset Index) (received : Index → ZMod modulus) (budget : ℕ) :
    FiniteDecodeResult (Fin 2 → ZMod modulus) := by
  classical
  exact finiteDecode (fun state =>
    decide (fitsDamagedRecord erased budget received
      (sampledRecord coefficient times state)))

/-- A successful finite decision is exactly a unique fitting initial state. -/
theorem finiteDamageDecode_unique_iff {Index : Type*} [Fintype Index] [DecidableEq Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ)
    (erased : Finset Index) (received : Index → ZMod modulus) (budget : ℕ)
    (state : Fin 2 → ZMod modulus) :
    finiteDamageDecode modulus coefficient times erased received budget = .unique state ↔
      fitsDamagedRecord erased budget received (sampledRecord coefficient times state) ∧
        ∀ candidate,
          fitsDamagedRecord erased budget received
            (sampledRecord coefficient times candidate) → candidate = state := by
  classical
  unfold finiteDamageDecode
  constructor
  · intro result
    constructor
    · simpa only [decide_eq_true_eq] using finiteDecode_unique_sound _ state result
    · intro candidate admitted
      exact finiteDecode_unique_only _ state result candidate
        (by simpa only [decide_eq_true_eq] using admitted)
  · rintro ⟨admitted, only⟩
    apply finiteDecode_unique_complete
    · simpa only [decide_eq_true_eq] using admitted
    · intro candidate candidate_fits
      exact only candidate (by simpa only [decide_eq_true_eq] using candidate_fits)

/-- Inconsistency means no initial state fits the damaged record. -/
theorem finiteDamageDecode_inconsistent_iff {Index : Type*} [Fintype Index]
    [DecidableEq Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (erased : Finset Index)
    (received : Index → ZMod modulus) (budget : ℕ) :
    finiteDamageDecode modulus coefficient times erased received budget = .inconsistent ↔
      ∀ state : Fin 2 → ZMod modulus,
        ¬ fitsDamagedRecord erased budget received
          (sampledRecord coefficient times state) := by
  classical
  unfold finiteDamageDecode
  simpa only [decide_eq_false_iff_not] using
    (finiteDecode_inconsistent_iff (fun state : Fin 2 → ZMod modulus =>
      decide (fitsDamagedRecord erased budget received
        (sampledRecord coefficient times state))))

/-- Ambiguity means at least two distinct initial states fit. -/
theorem finiteDamageDecode_ambiguous_iff {Index : Type*} [Fintype Index]
    [DecidableEq Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (erased : Finset Index)
    (received : Index → ZMod modulus) (budget : ℕ) :
    finiteDamageDecode modulus coefficient times erased received budget = .ambiguous ↔
      ∃ first second : Fin 2 → ZMod modulus, first ≠ second ∧
        fitsDamagedRecord erased budget received
          (sampledRecord coefficient times first) ∧
        fitsDamagedRecord erased budget received
          (sampledRecord coefficient times second) := by
  classical
  unfold finiteDamageDecode
  simpa only [decide_eq_true_eq] using
    (finiteDecode_ambiguous_iff (fun state : Fin 2 → ZMod modulus =>
      decide (fitsDamagedRecord erased budget received
        (sampledRecord coefficient times state))))

/-- Under the proved uniform damage bound, an allowed actual record is returned. -/
theorem finiteDamageDecode_returns_actual {Index : Type*} [Fintype Index]
    [DecidableEq Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (budget erasureCount : ℕ)
    (uniform : uniformStateRecovery (modulus := modulus)
      coefficient times budget erasureCount)
    (actual : Fin 2 → ZMod modulus) (erased : Finset Index)
    (erased_size : erased.card = erasureCount)
    (received : Index → ZMod modulus)
    (allowed : fitsDamagedRecord erased budget received
      (sampledRecord coefficient times actual)) :
    finiteDamageDecode modulus coefficient times erased received budget = .unique actual := by
  apply (finiteDamageDecode_unique_iff modulus coefficient times erased received
    budget actual).2
  refine ⟨allowed, ?_⟩
  obtain ⟨witness, _, only⟩ := unique_state_from_allowed_record coefficient times budget
    erasureCount uniform actual erased erased_size received allowed
  have same : actual = witness := only actual allowed
  intro candidate candidate_fits
  exact (only candidate candidate_fits).trans same.symm

end Continuance.ScheduledRecovery
