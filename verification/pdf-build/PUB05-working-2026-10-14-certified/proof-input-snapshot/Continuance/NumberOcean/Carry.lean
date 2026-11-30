import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Transferring an integer recurrence from states to emitted digits

The quotient balance is an equality of integers. The two carry equalities
retain the full multiples of the modulus discarded by the modular recurrence.
Source: PUB01, Theorem 8.
-/

namespace Continuance.NumberOcean

/-- The numerator whose exact division defines the signed wrap-carry. -/
def carryNumerator (degree : ℕ) (coefficient state : ℕ → ℤ) (n : ℕ) : ℤ :=
  (∑ j ∈ Finset.range degree, coefficient j * state (n + j)) - state (n + degree)

/-- The signed wrap-carry, when its numerator is divisible by the modulus. -/
def signedWrapCarry (modulus : ℤ) (degree : ℕ)
    (coefficient state : ℕ → ℤ) (n : ℕ) : ℤ :=
  carryNumerator degree coefficient state n / modulus

/-- Divisibility makes the state recurrence an exact integer equality. -/
theorem state_carry_balance (modulus : ℤ) (degree : ℕ)
    (coefficient state : ℕ → ℤ) (n : ℕ)
    (integral_carry : modulus ∣ carryNumerator degree coefficient state n) :
    state (n + degree) =
      (∑ j ∈ Finset.range degree, coefficient j * state (n + j)) -
        modulus * signedWrapCarry modulus degree coefficient state n := by
  have cancellation := Int.ediv_mul_cancel integral_carry
  dsimp [signedWrapCarry]
  rw [mul_comm modulus, cancellation]
  dsimp [carryNumerator]
  ring

/-- The recurrence residual in the digits equals the next carry minus the scaled current carry. -/
theorem carry_to_digit_transfer (modulus base : ℤ) (degree n : ℕ)
    (coefficient state digit carry : ℕ → ℤ)
    (modulus_nonzero : modulus ≠ 0)
    (digit_balance : ∀ k, modulus * digit k = base * state k - state (k + 1))
    (current_carry : state (n + degree) =
      (∑ j ∈ Finset.range degree, coefficient j * state (n + j)) - modulus * carry n)
    (next_carry : state (n + 1 + degree) =
      (∑ j ∈ Finset.range degree, coefficient j * state (n + 1 + j)) -
        modulus * carry (n + 1)) :
    digit (n + degree) -
        (∑ j ∈ Finset.range degree, coefficient j * digit (n + j)) =
      carry (n + 1) - base * carry n := by
  have weighted_balance :
      modulus * (∑ j ∈ Finset.range degree, coefficient j * digit (n + j)) =
        base * (∑ j ∈ Finset.range degree, coefficient j * state (n + j)) -
          (∑ j ∈ Finset.range degree, coefficient j * state (n + 1 + j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have index : n + j + 1 = n + 1 + j := by omega
    have balance := digit_balance (n + j)
    rw [index] at balance
    linear_combination (coefficient j) * balance
  have final_balance := digit_balance (n + degree)
  have index : n + degree + 1 = n + 1 + degree := by omega
  rw [index] at final_balance
  apply mul_left_cancel₀ modulus_nonzero
  linear_combination final_balance - weighted_balance +
    base * current_carry - next_carry

/-- The manuscript's carries supply the two state balances used in the transfer. -/
theorem integral_carries_to_digits (modulus base : ℤ) (degree n : ℕ)
    (coefficient state digit : ℕ → ℤ) (modulus_nonzero : modulus ≠ 0)
    (digit_balance : ∀ k, modulus * digit k = base * state k - state (k + 1))
    (current_integral : modulus ∣ carryNumerator degree coefficient state n)
    (next_integral : modulus ∣ carryNumerator degree coefficient state (n + 1)) :
    digit (n + degree) -
        (∑ j ∈ Finset.range degree, coefficient j * digit (n + j)) =
      signedWrapCarry modulus degree coefficient state (n + 1) -
        base * signedWrapCarry modulus degree coefficient state n := by
  exact carry_to_digit_transfer modulus base degree n coefficient state digit
    (signedWrapCarry modulus degree coefficient state) modulus_nonzero digit_balance
    (state_carry_balance modulus degree coefficient state n current_integral)
    (state_carry_balance modulus degree coefficient state (n + 1) next_integral)

end Continuance.NumberOcean
