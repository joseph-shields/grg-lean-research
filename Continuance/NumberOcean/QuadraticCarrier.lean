import Mathlib.Algebra.Ring.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# A reversible two-coordinate carrier

The update sends `(a, f)` to `(f, a + κ f)`. These polynomial identities
hold in every commutative ring, including the modular rings in the paper.

Source: PUB01, Proposition 10; the retained-coordinate part of Theorem 11.
-/

namespace Continuance.NumberOcean

variable {R : Type*} [CommRing R]

/-- Continue the two-coordinate recurrence by one step. -/
def advance (coefficient : R) (state : R × R) : R × R :=
  (state.2, state.1 + coefficient * state.2)

/-- Recover the state before the last step. -/
def reverse (coefficient : R) (state : R × R) : R × R :=
  (state.2 - coefficient * state.1, state.1)

@[simp] theorem reverse_after_continue (coefficient : R) (state : R × R) :
    reverse coefficient (advance coefficient state) = state := by
  ext <;> simp [advance, reverse]

@[simp] theorem continue_after_reverse (coefficient : R) (state : R × R) :
    advance coefficient (reverse coefficient state) = state := by
  ext <;> simp [advance, reverse]

/-- The oriented area of the state and its successor. -/
def orientedArea (coefficient : R) (state : R × R) : R :=
  state.1 ^ 2 + coefficient * state.1 * state.2 - state.2 ^ 2

/-- Every continuation reverses the sign of the oriented area. -/
theorem oriented_area_changes_sign (coefficient : R) (state : R × R) :
    orientedArea coefficient (advance coefficient state) =
      -orientedArea coefficient state := by
  dsimp [orientedArea, advance]
  ring

/-- The coefficients of the recurrence, starting at zero and one. -/
def recurrenceCoefficient {S : Type*} [Semiring S] (coefficient : S) : ℕ → S
  | 0 => 0
  | 1 => 1
  | n + 2 => coefficient * recurrenceCoefficient coefficient (n + 1) +
      recurrenceCoefficient coefficient n

/-- The exact coordinates after any positive number of steps. -/
theorem repeated_continuation (coefficient : R) (state : R × R) (n : ℕ) :
    (advance coefficient)^[n + 1] state =
      (recurrenceCoefficient coefficient n * state.1 +
        recurrenceCoefficient coefficient (n + 1) * state.2,
       recurrenceCoefficient coefficient (n + 1) * state.1 +
        recurrenceCoefficient coefficient (n + 2) * state.2) := by
  induction n with
  | zero => simp [recurrenceCoefficient, advance]
  | succ n induction_hypothesis =>
      rw [Function.iterate_succ_apply', induction_hypothesis]
      ext <;> simp only [advance, recurrenceCoefficient]
      all_goals ring

/-- The two-column determinant agrees with the stated area polynomial. -/
theorem successor_determinant (coefficient : R) (state : R × R) :
    state.1 * (advance coefficient state).2 -
        (advance coefficient state).1 * state.2 = orientedArea coefficient state := by
  dsimp [advance, orientedArea]
  ring

/-- The complementary scalar root also satisfies the root equation. -/
theorem complementary_root (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) :
    (coefficient - root) ^ 2 = coefficient * (coefficient - root) + 1 := by
  calc
    (coefficient - root) ^ 2 =
        coefficient * (coefficient - root) + (root ^ 2 - coefficient * root) := by ring
    _ = coefficient * (coefficient - root) + 1 := by rw [root_equation]; ring

/-- The product of the two roots is minus one. -/
theorem complementary_roots_product (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) :
    root * (coefficient - root) = -1 := by
  calc
    root * (coefficient - root) = coefficient * root - root ^ 2 := by ring
    _ = -1 := by rw [root_equation]; ring

/-- The first scalar root is a unit, even over a composite modular ring. -/
theorem scalar_root_is_unit (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) : IsUnit root := by
  apply IsUnit.of_mul_eq_one (-(coefficient - root))
  rw [mul_neg, complementary_roots_product coefficient root root_equation, neg_neg]

/-- The complementary root is also a unit. -/
theorem complementary_root_is_unit (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) : IsUnit (coefficient - root) :=
  scalar_root_is_unit coefficient (coefficient - root)
    (complementary_root coefficient root root_equation)

/-- Retain the scalar reading together with the coordinate it would discard. -/
def retainedCoordinates (root : R) (state : R × R) : R × R :=
  (state.1 + root * state.2, state.2)

/-- Reconstruct the original pair without division or an invertibility condition. -/
def restoreCoordinates (root : R) (reading : R × R) : R × R :=
  (reading.1 - root * reading.2, reading.2)

@[simp] theorem restore_retained_coordinates (root : R) (state : R × R) :
    restoreCoordinates root (retainedCoordinates root state) = state := by
  ext <;> simp [restoreCoordinates, retainedCoordinates]

@[simp] theorem retain_restored_coordinates (root : R) (reading : R × R) :
    retainedCoordinates root (restoreCoordinates root reading) = reading := by
  ext <;> simp [restoreCoordinates, retainedCoordinates]

/-- The root equation makes the retained update triangular. -/
theorem retained_update_is_triangular (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) (state : R × R) :
    retainedCoordinates root (advance coefficient state) =
      (root * (retainedCoordinates root state).1,
       (retainedCoordinates root state).1 +
         (coefficient - root) * (retainedCoordinates root state).2) := by
  ext
  · dsimp [retainedCoordinates, advance]
    calc
      state.2 + root * (state.1 + coefficient * state.2) =
          root * state.1 + (coefficient * root + 1) * state.2 := by ring
      _ = root * (state.1 + root * state.2) := by rw [← root_equation]; ring
  · dsimp [retainedCoordinates, advance]
    ring

/-- The two simultaneous scalar readings recover the oriented area. -/
theorem dual_reading_product (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) (state : R × R) :
    (state.1 + root * state.2) *
        (state.1 + (coefficient - root) * state.2) = orientedArea coefficient state := by
  calc
    _ = state.1 ^ 2 + coefficient * state.1 * state.2 +
        (root * (coefficient - root)) * state.2 ^ 2 := by ring
    _ = orientedArea coefficient state := by
      rw [complementary_roots_product coefficient root root_equation]
      dsimp [orientedArea]
      ring

/-- The squared root difference is the discriminant. -/
theorem root_gap_discriminant (coefficient root : R)
    (root_equation : root ^ 2 = coefficient * root + 1) :
    ((coefficient - root) - root) ^ 2 = coefficient ^ 2 + 4 := by
  calc
    _ = coefficient ^ 2 + 4 * (root ^ 2 - coefficient * root) := by ring
    _ = coefficient ^ 2 + 4 := by rw [root_equation]; ring

/-- Two scalar readings recover the second coordinate when their difference has an inverse. -/
theorem dual_readings_recover_second (firstRoot secondRoot inverseDifference : R)
    (inverse_equation : inverseDifference * (secondRoot - firstRoot) = 1)
    (state : R × R) :
    inverseDifference * ((state.1 + secondRoot * state.2) -
        (state.1 + firstRoot * state.2)) = state.2 := by
  calc
    _ = (inverseDifference * (secondRoot - firstRoot)) * state.2 := by ring
    _ = state.2 := by rw [inverse_equation]; simp

/-- After recovering the second coordinate, the first follows without another inverse. -/
theorem dual_readings_recover_first (firstRoot secondRoot inverseDifference : R)
    (inverse_equation : inverseDifference * (secondRoot - firstRoot) = 1)
    (state : R × R) :
    (state.1 + firstRoot * state.2) - firstRoot *
      (inverseDifference * ((state.1 + secondRoot * state.2) -
        (state.1 + firstRoot * state.2))) = state.1 := by
  rw [dual_readings_recover_second firstRoot secondRoot inverseDifference inverse_equation]
  ring

end Continuance.NumberOcean
