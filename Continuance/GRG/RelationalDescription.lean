import Continuance.NumberOcean.EncodingDescent
import Continuance.NumberOcean.PartitionRefinement

/-!
# GRG T2: the enhanced profile is the existing future-sufficient state

Source: GRG condensed construction v0.15, T2; atlas T2a–b.
Actions include the permitted fixed parameters. Partial-operation domains
remain part of the readout/descent condition, as in EncodingDescent.
-/

namespace Continuance.GRG

open Continuance.NumberOcean

variable {State Action Observer Value Enhanced : Type*}

/-- All required readings after all admitted finite continuations. -/
def observationProfile (update : Action → State → State)
    (read : Observer → State → Value) (state : State) :
    Observer → List Action → Value :=
  fun observer actions => read observer (run update actions state)

/-- The new equality of profiles is exactly the old equivalence relation. -/
theorem profile_eq_iff_future_equivalent
    (update : Action → State → State) (read : Observer → State → Value)
    (first second : State) :
    observationProfile update read first = observationProfile update read second ↔
      FutureEquivalent update read first second := by
  constructor
  · intro h observer actions
    exact congrFun (congrFun h observer) actions
  · intro h
    exact funext (fun observer => funext (h observer))

/-- Advance a description by prefixing the next admitted operation. -/
def profileUpdate (action : Action) (profile : Observer → List Action → Value) :
    Observer → List Action → Value :=
  fun observer actions => profile observer (action :: actions)

/-- T2's continuation equation uses the existing left-to-right executor. -/
theorem profile_update (update : Action → State → State)
    (read : Observer → State → Value) (action : Action) (state : State) :
    observationProfile update read (update action state) =
      profileUpdate action (observationProfile update read state) := rfl

/-- Read the present from the empty continuation. -/
theorem profile_present (update : Action → State → State)
    (read : Observer → State → Value) (observer : Observer) (state : State) :
    observationProfile update read state observer [] = read observer state := rfl

/-- The existing quotient is also the quotient by the enhanced profiles. -/
theorem profile_quotient_equality (update : Action → State → State)
    (read : Observer → State → Value) (first second : State) :
    Quotient.mk (futureSetoid update read) first =
        Quotient.mk (futureSetoid update read) second ↔
      observationProfile update read first = observationProfile update read second := by
  rw [quotient_equality_iff_future_equivalence,
    profile_eq_iff_future_equivalent]

/-- Every exact encoding preserves the distinctions required by the profile. -/
theorem exact_encoding_preserves_profile
    (update : Action → State → State) (read : Observer → State → Value)
    (enhancedUpdate : Action → Enhanced → Enhanced)
    (enhancedRead : Observer → Enhanced → Value) (encode : State → Enhanced)
    (hupdate : ∀ action state,
      encode (update action state) = enhancedUpdate action (encode state))
    (hread : ∀ observer state, read observer state = enhancedRead observer (encode state))
    {first second : State} (h : encode first = encode second) :
    observationProfile update read first = observationProfile update read second := by
  rw [profile_eq_iff_future_equivalent]
  exact exact_encoding_implies_future_equivalence update read enhancedUpdate
    enhancedRead encode hupdate hread h

/-- Changing to an equivalent richer representation transports every reading. -/
theorem equivalent_representation_preserves_profile
    (update : Action → State → State) (read : Observer → State → Value)
    (enhance : State ≃ Enhanced) (state : State) :
    observationProfile
        (fun action point => enhance (update action (enhance.symm point)))
        (fun observer point => read observer (enhance.symm point))
        (enhance state) = observationProfile update read state := by
  funext observer actions
  have h := encoding_preserves_sequences update
    (fun action point => enhance (update action (enhance.symm point)))
    enhance (by intro action point; simp) actions state
  change read observer (enhance.symm (_)) = read observer (run update actions state)
  rw [← h, Equiv.symm_apply_apply]

/-- The enriched spelling retains the established partial-operation criterion. -/
theorem partial_description_iff_domain_and_output
    (encode : State → Enhanced) (update : State → Option State) :
    ExactImagePartialUpdate encode update ↔
      (∀ first second, encode first = encode second →
        ((update first).isSome ↔ (update second).isSome)) ∧
      (∀ first second firstNext secondNext,
        encode first = encode second →
        update first = some firstNext → update second = some secondNext →
        encode firstNext = encode secondNext) := by
  rw [exact_image_partial_update_iff_fibre_condition,
    partial_update_fibre_condition_iff_domain_and_output]

/-- One-hole application contexts retain every other argument as a parameter. -/
abbrev ApplicationContext (State Operation : Type*) (arity : Operation → ℕ) :=
  Σ op : Operation, (Fin (arity op)) × (Fin (arity op) → State)

def applyContext {Operation : Type*} {arity : Operation → ℕ}
    (operation : (op : Operation) → (Fin (arity op) → State) → State)
    (context : ApplicationContext State Operation arity) (state : State) : State :=
  operation context.1 (Function.update context.2.2 context.2.1 state)

/-- The existing future equivalence is a congruence for finite-arity operations
when their admitted one-hole contexts are included among the actions. -/
theorem context_profile_congruence {Operation : Type*} {arity : Operation → ℕ}
    (operation : (op : Operation) → (Fin (arity op) → State) → State)
    (read : Observer → State → Value) (op : Operation)
    (first second : Fin (arity op) → State)
    (hargs : ∀ i, FutureEquivalent (applyContext operation) read (first i) (second i)) :
    FutureEquivalent (applyContext operation) read (operation op first) (operation op second) := by
  classical
  let patched (s : Finset (Fin (arity op))) : Fin (arity op) → State :=
    fun i => if i ∈ s then second i else first i
  have hpatch : ∀ s, FutureEquivalent (applyContext operation) read
      (operation op first) (operation op (patched s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have hrefl : FutureEquivalent (applyContext operation) read
            (operation op first) (operation op first) := fun _ _ => rfl
        simpa [patched] using hrefl
    | @insert i s hnot ih =>
        have hleft : Function.update (patched s) i (first i) = patched s := by
          funext j
          by_cases hji : j = i
          · subst j; simp [patched, hnot]
          · simp [Function.update, hji]
        have hright : Function.update (patched s) i (second i) = patched (insert i s) := by
          funext j
          by_cases hji : j = i
          · subst j; simp [patched]
          · simp [Function.update, hji, patched]
        have hstep := future_equivalence_preserved_by_update (applyContext operation) read
          (hargs i) (⟨op, i, patched s⟩ : ApplicationContext State Operation arity)
        change FutureEquivalent (applyContext operation) read
          (operation op (Function.update (patched s) i (first i)))
          (operation op (Function.update (patched s) i (second i))) at hstep
        rw [hleft, hright] at hstep
        exact (futureSetoid (applyContext operation) read).trans ih hstep
  simpa [patched] using hpatch Finset.univ

end Continuance.GRG
