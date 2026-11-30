import Continuance.ScheduledRecovery.Fibres
import Mathlib.Data.List.Fold

/-!
# Source-aligned Euclidean coefficient loop

The supplied PUB02 `bezout` routine updates two nonnegative remainders and
four signed coefficients. This models its inner loop on the validated
`recover_exact` domain, where the starting gcd and every new multiplier are
nonnegative. The source also accepts arbitrary integer lists; that larger
standalone domain is a separate software-review obligation.
-/

namespace Continuance.ScheduledRecovery

/-- The two remainder rows and their coefficients for original inputs `a,b`. -/
structure EuclidState where
  r0 : ℕ
  r1 : ℕ
  s0 : ℤ
  s1 : ℤ
  t0 : ℤ
  t1 : ℤ

/-- Each row is an integer linear combination of the two original inputs. -/
def euclidInvariant (a b : ℕ) (state : EuclidState) : Prop :=
  (state.r0 : ℤ) = state.s0 * a + state.t0 * b ∧
  (state.r1 : ℤ) = state.s1 * a + state.t1 * b

/-- One execution of the six-variable assignment inside Python's `while r1`. -/
def euclidStep (state : EuclidState) : EuclidState :=
  let quotient := state.r0 / state.r1
  { r0 := state.r1
    r1 := state.r0 % state.r1
    s0 := state.s1
    s1 := state.s0 - quotient * state.s1
    t0 := state.t1
    t1 := state.t0 - quotient * state.t1 }

/-- The source initialization for one pair of nonnegative inputs. -/
def euclidInitial (a b : ℕ) : EuclidState :=
  ⟨a, b, 1, 0, 0, 1⟩

theorem euclid_initial_invariant (a b : ℕ) :
    euclidInvariant a b (euclidInitial a b) := by
  simp [euclidInvariant, euclidInitial]

/-- Every nonzero-remainder iteration preserves both Bézout equations. -/
theorem euclid_step_preserves_invariant (a b : ℕ) (state : EuclidState)
    (invariant : euclidInvariant a b state) :
    euclidInvariant a b (euclidStep state) := by
  rcases invariant with ⟨first, second⟩
  constructor
  · simpa [euclidInvariant, euclidStep] using second
  · change ((state.r0 % state.r1 : ℕ) : ℤ) =
        (state.s0 - (state.r0 / state.r1 : ℕ) * state.s1) * a +
        (state.t0 - (state.r0 / state.r1 : ℕ) * state.t1) * b
    have division :
        ((state.r0 % state.r1 : ℕ) : ℤ) =
          (state.r0 : ℤ) - (state.r0 / state.r1 : ℕ) * (state.r1 : ℤ) := by
      have identity :
          ((state.r0 % state.r1 : ℕ) : ℤ) +
            (state.r1 : ℤ) * (state.r0 / state.r1 : ℕ) = state.r0 := by
        exact_mod_cast Nat.mod_add_div state.r0 state.r1
      calc
        _ = (state.r0 : ℤ) - (state.r1 : ℤ) *
            (state.r0 / state.r1 : ℕ) := by omega
        _ = _ := by ring
    rw [division, first, second]
    ring

/-- Euclid's remainder step preserves the gcd of the two rows. -/
theorem euclid_step_preserves_gcd (state : EuclidState) :
    Nat.gcd (euclidStep state).r0 (euclidStep state).r1 =
      Nat.gcd state.r0 state.r1 := by
  change Nat.gcd state.r1 (state.r0 % state.r1) = Nat.gcd state.r0 state.r1
  calc
    _ = Nat.gcd (state.r0 % state.r1) state.r1 := Nat.gcd_comm _ _
    _ = Nat.gcd state.r1 state.r0 := (Nat.gcd_rec state.r1 state.r0).symm
    _ = Nat.gcd state.r0 state.r1 := Nat.gcd_comm _ _

/-- A positive second remainder strictly falls after one iteration. -/
theorem euclid_step_decreases (state : EuclidState) (positive : 0 < state.r1) :
    (euclidStep state).r1 < state.r1 := by
  simpa [euclidStep] using Nat.mod_lt state.r0 positive

/-- Execute the source's remainder loop until the second row is zero. -/
def euclidRun (state : EuclidState) : EuclidState :=
  if state.r1 = 0 then state else euclidRun (euclidStep state)
termination_by state.r1
decreasing_by
  apply euclid_step_decreases
  omega

/-- The loop terminates at zero, keeps its coefficient equations, and
returns the same gcd as the input remainder pair. -/
theorem euclid_run_spec (a b : ℕ) (state : EuclidState)
    (invariant : euclidInvariant a b state) :
    (euclidRun state).r1 = 0 ∧
      euclidInvariant a b (euclidRun state) ∧
      Nat.gcd (euclidRun state).r0 (euclidRun state).r1 =
        Nat.gcd state.r0 state.r1 := by
  rw [euclidRun]
  split
  · case isTrue zero => exact ⟨zero, invariant, rfl⟩
  · case isFalse nonzero =>
      have nextInvariant := euclid_step_preserves_invariant a b state invariant
      have next := euclid_run_spec a b (euclidStep state) nextInvariant
      refine ⟨next.1, next.2.1, ?_⟩
      calc
        Nat.gcd (euclidRun (euclidStep state)).r0
            (euclidRun (euclidStep state)).r1 =
          Nat.gcd (euclidStep state).r0 (euclidStep state).r1 := next.2.2
        _ = Nat.gcd state.r0 state.r1 := euclid_step_preserves_gcd state
termination_by state.r1
decreasing_by
  apply euclid_step_decreases
  omega

/-- On the nonnegative input domain used by `recover_exact`, the inner
source loop returns the gcd and signed Bézout coefficients. -/
theorem euclid_initial_result (a b : ℕ) :
    (euclidRun (euclidInitial a b)).r0 = Nat.gcd a b ∧
      ((euclidRun (euclidInitial a b)).r0 : ℤ) =
        (euclidRun (euclidInitial a b)).s0 * a +
          (euclidRun (euclidInitial a b)).t0 * b := by
  obtain ⟨zero, invariant, gcd⟩ :=
    euclid_run_spec a b (euclidInitial a b) (euclid_initial_invariant a b)
  constructor
  · rw [zero] at gcd
    simpa [euclidInitial] using gcd
  · exact invariant.1

/-- The linear combination represented by the source's coefficient list. -/
def weightedSum (coefficients : List ℤ) (values : List ℕ) : ℤ :=
  ((coefficients.zip values).map (fun pair => pair.1 * (pair.2 : ℤ))).sum

theorem weighted_sum_scale (scale : ℤ) (coefficients : List ℤ)
    (values : List ℕ) :
    weightedSum (coefficients.map (scale * ·)) values =
      scale * weightedSum coefficients values := by
  induction coefficients generalizing values with
  | nil => simp [weightedSum]
  | cons coefficient rest induction_hypothesis =>
      cases values with
      | nil => simp [weightedSum]
      | cons value tail =>
          simp only [List.map_cons, weightedSum, List.zip_cons_cons,
            List.map_cons, List.sum_cons]
          have tailEq :
              (((rest.map (scale * ·)).zip tail).map
                (fun pair => pair.1 * (pair.2 : ℤ))).sum =
                scale * weightedSum rest tail := by
            simpa [weightedSum] using induction_hypothesis tail
          rw [tailEq]
          simp only [weightedSum]
          ring

theorem weighted_sum_append_one (coefficients : List ℤ) (values : List ℕ)
    (lengths : coefficients.length = values.length) (coefficient : ℤ) (value : ℕ) :
    weightedSum (coefficients ++ [coefficient]) (values ++ [value]) =
      weightedSum coefficients values + coefficient * value := by
  induction coefficients generalizing values with
  | nil =>
      cases values with
      | nil => simp [weightedSum]
      | cons first rest => simp at lengths
  | cons first rest induction_hypothesis =>
      cases values with
      | nil => simp at lengths
      | cons head tail =>
          have tailLengths : rest.length = tail.length := by simpa using lengths
          simp only [List.cons_append, weightedSum, List.zip_cons_cons,
            List.map_cons, List.sum_cons]
          have tailEq :
              (((rest ++ [coefficient]).zip (tail ++ [value])).map
                (fun pair => pair.1 * (pair.2 : ℤ))).sum =
                weightedSum rest tail + coefficient * value := by
            simpa [weightedSum] using induction_hypothesis tail tailLengths
          rw [tailEq]
          simp only [weightedSum]
          ring

/-- One outer-loop iteration multiplies all previous coefficients by the
new gcd coefficient and appends the new input's coefficient. -/
def bezoutExtend (accumulator : ℕ × List ℤ) (value : ℕ) : ℕ × List ℤ :=
  let result := euclidRun (euclidInitial accumulator.1 value)
  (result.r0, accumulator.2.map (result.s0 * ·) ++ [result.t0])

/-- The exact list update in the source preserves length and the global
linear-combination equation, and folds the gcd with the new value. -/
theorem bezout_extend_correct (accumulator : ℕ × List ℤ)
    (values : List ℕ) (value : ℕ)
    (lengths : accumulator.2.length = values.length)
    (combination : weightedSum accumulator.2 values = accumulator.1) :
    (bezoutExtend accumulator value).2.length = (values ++ [value]).length ∧
      weightedSum (bezoutExtend accumulator value).2 (values ++ [value]) =
        (bezoutExtend accumulator value).1 ∧
      (bezoutExtend accumulator value).1 = Nat.gcd accumulator.1 value := by
  let result := euclidRun (euclidInitial accumulator.1 value)
  have resultSpec := euclid_initial_result accumulator.1 value
  change (accumulator.2.map (result.s0 * ·) ++ [result.t0]).length =
      (values ++ [value]).length ∧
    weightedSum (accumulator.2.map (result.s0 * ·) ++ [result.t0])
      (values ++ [value]) = result.r0 ∧
    result.r0 = Nat.gcd accumulator.1 value
  refine ⟨by simp [lengths], ?_, resultSpec.1⟩
  rw [weighted_sum_append_one _ _ (by simp [lengths]),
    weighted_sum_scale, combination]
  exact resultSpec.2.symm

/-- Every outer-loop prefix has one coefficient per processed value, and
its weighted sum is the current gcd. -/
theorem bezout_fold_combination (processed rest : List ℕ)
    (accumulator : ℕ × List ℤ)
    (lengths : accumulator.2.length = processed.length)
    (combination : weightedSum accumulator.2 processed = accumulator.1) :
    (rest.foldl bezoutExtend accumulator).2.length =
      (processed ++ rest).length ∧
    weightedSum (rest.foldl bezoutExtend accumulator).2 (processed ++ rest) =
      (rest.foldl bezoutExtend accumulator).1 := by
  induction rest generalizing processed accumulator with
  | nil => simpa using And.intro lengths combination
  | cons value tail induction_hypothesis =>
      obtain ⟨newLength, newCombination, _⟩ :=
        bezout_extend_correct accumulator processed value lengths combination
      have next := induction_hypothesis (processed ++ [value])
        (bezoutExtend accumulator value) newLength newCombination
      simpa [List.foldl_cons, List.append_assoc] using next

/-- The outer-loop gcd component is exactly left-to-right gcd folding. -/
theorem bezout_fold_gcd (rest : List ℕ) (accumulator : ℕ × List ℤ) :
    (rest.foldl bezoutExtend accumulator).1 =
      rest.foldl Nat.gcd accumulator.1 := by
  induction rest generalizing accumulator with
  | nil => rfl
  | cons value tail induction_hypothesis =>
      have step : (bezoutExtend accumulator value).1 =
          Nat.gcd accumulator.1 value :=
        (euclid_initial_result accumulator.1 value).1
      simpa [List.foldl_cons, step] using
        induction_hypothesis (bezoutExtend accumulator value)

/-- The source's nonempty-list initialization and outer coefficient fold. -/
def sourceBezoutNonempty (first : ℕ) (rest : List ℕ) : ℕ × List ℤ :=
  rest.foldl bezoutExtend (first, [1])

/-- The complete source-aligned algorithm returns the gcd and one signed
coefficient per input, with their exact integer linear combination. -/
theorem source_bezout_nonempty_correct (first : ℕ) (rest : List ℕ) :
    (sourceBezoutNonempty first rest).2.length = (first :: rest).length ∧
    weightedSum (sourceBezoutNonempty first rest).2 (first :: rest) =
      (sourceBezoutNonempty first rest).1 ∧
    (sourceBezoutNonempty first rest).1 = rest.foldl Nat.gcd first := by
  have initialLength : ([1] : List ℤ).length = ([first] : List ℕ).length := rfl
  have initialCombination : weightedSum [1] [first] = first := by
    simp [weightedSum]
  have fold := bezout_fold_combination [first] rest (first, [1])
    initialLength initialCombination
  have gcd := bezout_fold_gcd rest (first, [1])
  rcases fold with ⟨length, combination⟩
  simpa [sourceBezoutNonempty] using
    (show _ ∧ _ ∧ _ from ⟨length, combination, gcd⟩)

/-- The source's left-to-right gcd loop equals the existing scheduled-fibre
gcd definition, which combines the same nonnegative values from the right. -/
theorem source_bezout_gcd_eq_common_divisor (first : ℕ) (rest : List ℕ) :
    (sourceBezoutNonempty first rest).1 = commonDivisor first rest := by
  rw [(source_bezout_nonempty_correct first rest).2.2]
  have folded : commonDivisor first rest = rest.foldr Nat.gcd first := by
    induction rest with
    | nil => rfl
    | cons value tail induction_hypothesis =>
        simp [commonDivisor, induction_hypothesis]
  rw [folded]
  exact List.foldl_eq_foldr

end Continuance.ScheduledRecovery
