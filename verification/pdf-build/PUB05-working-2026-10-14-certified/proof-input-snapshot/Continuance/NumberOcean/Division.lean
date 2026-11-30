import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Quotients, remainders and composed updates

The state update multiplies a nonnegative integer and retains its remainder.
The visible output is the corresponding quotient. The identities below hold
for every positive modulus, so they also cover the paper's finite state space.

Source: PUB01, Proposition 1 (state composition and quotient balance).
-/

namespace Continuance.NumberOcean

/-- The state retained after multiplication. -/
def successor (modulus multiplier state : ℕ) : ℕ :=
  (multiplier * state) % modulus

/-- The quotient emitted by the same operation. -/
def emittedQuotient (modulus multiplier state : ℕ) : ℕ :=
  (multiplier * state) / modulus

/-- The quotient and remainder together retain the whole multiplied state. -/
theorem quotient_remainder_balance (modulus multiplier state : ℕ) :
    modulus * emittedQuotient modulus multiplier state +
        successor modulus multiplier state = multiplier * state := by
  exact Nat.div_add_mod (multiplier * state) modulus

/-- A positive modulus keeps every successor inside its canonical state space. -/
theorem successor_is_valid (modulus multiplier state : ℕ)
    (positive_modulus : 0 < modulus) :
    successor modulus multiplier state < modulus := by
  exact Nat.mod_lt _ positive_modulus

/-- Successive multiplications give the remainder of their product. -/
theorem successor_composition (modulus first second state : ℕ) :
    successor modulus first (successor modulus second state) =
      successor modulus (first * second) state := by
  simp only [successor, Nat.mul_mod, Nat.mod_mod, Nat.mul_assoc]

/-- The order of the two multipliers does not change the successor. -/
theorem successor_commutation (modulus first second state : ℕ) :
    successor modulus first (successor modulus second state) =
      successor modulus second (successor modulus first state) := by
  rw [successor_composition, successor_composition, Nat.mul_comm first second]

/-- Composing updates also composes their emitted quotients by this balance law. -/
theorem emitted_quotient_composition (modulus first second state : ℕ)
    (positive_modulus : 0 < modulus) :
    emittedQuotient modulus (first * second) state =
      first * emittedQuotient modulus second state +
        emittedQuotient modulus first (successor modulus second state) := by
  unfold emittedQuotient successor
  calc
    (first * second * state) / modulus =
        (first * (modulus * ((second * state) / modulus) +
          (second * state) % modulus)) / modulus := by
            rw [Nat.div_add_mod]
            rw [Nat.mul_assoc]
    _ = (modulus * (first * ((second * state) / modulus)) +
        first * ((second * state) % modulus)) / modulus := by
          congr 1
          ring
    _ = first * ((second * state) / modulus) +
        (first * ((second * state) % modulus)) / modulus := by
          exact Nat.mul_add_div positive_modulus _ _

/-- The same quotient balance with the multipliers in the opposite order. -/
theorem emitted_quotient_composition_reversed (modulus first second state : ℕ)
    (positive_modulus : 0 < modulus) :
    emittedQuotient modulus (first * second) state =
      second * emittedQuotient modulus first state +
        emittedQuotient modulus second (successor modulus first state) := by
  rw [Nat.mul_comm first second]
  exact emitted_quotient_composition modulus second first state positive_modulus

end Continuance.NumberOcean
