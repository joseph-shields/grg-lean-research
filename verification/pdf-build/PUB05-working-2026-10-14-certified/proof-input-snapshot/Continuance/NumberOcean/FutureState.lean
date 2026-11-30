import Mathlib.Data.Quot

/-!
# States distinguished by their admitted futures

Two states are equivalent when every permitted finite sequence of updates
produces the same specified readouts. Present agreement alone is insufficient.

Source: PUB01, Theorem 6 (coarsest future-sufficient state).
-/

namespace Continuance.NumberOcean

variable {State Action Observer Value : Type*}

/-- Apply the actions from left to right; the empty sequence leaves the state alone. -/
def run (update : Action → State → State) : List Action → State → State
  | [], state => state
  | action :: rest, state => run update rest (update action state)

/-- Agreement of every specified observation after every admitted finite future. -/
def FutureEquivalent (update : Action → State → State)
    (read : Observer → State → Value) (first second : State) : Prop :=
  ∀ observer actions, read observer (run update actions first) =
    read observer (run update actions second)

/-- Future agreement is an equivalence relation, and hence defines a quotient. -/
def futureSetoid (update : Action → State → State)
    (read : Observer → State → Value) : Setoid State where
  r := FutureEquivalent update read
  iseqv := {
    refl := fun _ _ _ => rfl
    symm := fun agreement observer actions => (agreement observer actions).symm
    trans := fun first second observer actions =>
      (first observer actions).trans (second observer actions)
  }

/-- Taking one more admitted step preserves future agreement. -/
theorem future_equivalence_preserved_by_update
    (update : Action → State → State) (read : Observer → State → Value)
    {first second : State} (agreement : FutureEquivalent update read first second)
    (action : Action) :
    FutureEquivalent update read (update action first) (update action second) := by
  intro observer actions
  exact agreement observer (action :: actions)

/-- The update on equivalence classes is independent of the representative chosen. -/
def quotientUpdate (update : Action → State → State)
    (read : Observer → State → Value) (action : Action) :
    Quotient (futureSetoid update read) → Quotient (futureSetoid update read) :=
  Quotient.map (update action)
    (fun _ _ agreement => future_equivalence_preserved_by_update update read agreement action)

/-- Present readouts also descend to equivalence classes. -/
def quotientRead (update : Action → State → State)
    (read : Observer → State → Value) (observer : Observer) :
    Quotient (futureSetoid update read) → Value :=
  Quotient.lift (read observer) (fun _ _ agreement => agreement observer [])

/-- The quotient encoding commutes with each admitted update. -/
theorem quotient_preserves_update
    (update : Action → State → State) (read : Observer → State → Value)
    (action : Action) (state : State) :
    Quotient.mk (futureSetoid update read) (update action state) =
      quotientUpdate update read action (Quotient.mk (futureSetoid update read) state) := by
  rfl

/-- The quotient encoding preserves each present readout. -/
theorem quotient_preserves_readout
    (update : Action → State → State) (read : Observer → State → Value)
    (observer : Observer) (state : State) :
    read observer state =
      quotientRead update read observer (Quotient.mk (futureSetoid update read) state) := by
  rfl

/-- Two quotient states agree exactly when all specified future readouts agree. -/
theorem quotient_equality_iff_future_equivalence
    (update : Action → State → State) (read : Observer → State → Value)
    (first second : State) :
    Quotient.mk (futureSetoid update read) first =
        Quotient.mk (futureSetoid update read) second ↔
      FutureEquivalent update read first second := by
  exact Quotient.eq

/-- An exact state encoding commutes with every finite update sequence. -/
theorem encoding_preserves_sequences {Encoded : Type*}
    (update : Action → State → State) (encodedUpdate : Action → Encoded → Encoded)
    (encode : State → Encoded)
    (preserves_update : ∀ action state,
      encode (update action state) = encodedUpdate action (encode state))
    (actions : List Action) (state : State) :
    encode (run update actions state) = run encodedUpdate actions (encode state) := by
  induction actions generalizing state with
  | nil => rfl
  | cons action rest induction_hypothesis =>
      simp only [run, induction_hypothesis, preserves_update]

/-- Every exact task encoding identifies only future-equivalent states.

This proves the coarseness claim: another exact encoding cannot merge states
that the future-equivalence quotient distinguishes.
-/
theorem exact_encoding_implies_future_equivalence {Encoded : Type*}
    (update : Action → State → State) (read : Observer → State → Value)
    (encodedUpdate : Action → Encoded → Encoded)
    (encodedRead : Observer → Encoded → Value) (encode : State → Encoded)
    (preserves_update : ∀ action state,
      encode (update action state) = encodedUpdate action (encode state))
    (preserves_readout : ∀ observer state, read observer state = encodedRead observer (encode state))
    {first second : State} (same_encoding : encode first = encode second) :
    FutureEquivalent update read first second := by
  intro observer actions
  rw [preserves_readout, preserves_readout,
    encoding_preserves_sequences update encodedUpdate encode preserves_update,
    encoding_preserves_sequences update encodedUpdate encode preserves_update,
    same_encoding]

end Continuance.NumberOcean
