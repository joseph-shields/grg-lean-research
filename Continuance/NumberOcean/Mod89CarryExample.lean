import Continuance.NumberOcean.CarryOperator
import Continuance.NumberOcean.StateLawTableExamples

/-! # Exact modulo-89 printed carry example

Source: frozen PUB01 lines 383–400 and supplied carry_89.csv. The printed
numbers are tied to the actual quotient-remainder trajectory. -/

namespace Continuance.NumberOcean

/-- The actual remainder from the source starting state one. -/
def mod89Remainder (n : ℕ) : ℤ := actualRemainderSequence 89 10 1 n
/-- The quotient digit emitted at that position. -/
def mod89Digit (n : ℕ) : ℤ := actualDigitSequence 89 10 1 n
/-- The degree-two signed wrap carry with coefficients one. -/
def mod89Carry (n : ℕ) : ℤ := signedWrapCarry 89 2 (fun _ => 1) mod89Remainder n

theorem mod89_printed_remainders :
    (List.range 10).map mod89Remainder = [1, 10, 11, 21, 32, 53, 85, 49, 45, 5] := by
  decide

theorem mod89_printed_digits :
    (List.range 10).map mod89Digit = [0, 1, 1, 2, 3, 5, 9, 5, 5, 0] := by
  decide

theorem mod89_source_identity : (10 : ℤ)^2 - 10 - 1 = 89 := by norm_num

theorem mod89_source_table_row_four :
    (mod89Digit 4, mod89Digit 5, mod89Digit 6, mod89Carry 4, mod89Carry 5,
      mod89Digit 6 - mod89Digit 5 - mod89Digit 4,
      mod89Carry 5 - 10 * mod89Carry 4) =
        (3, 5, 9, 0, 1, 1, 1) := by
  decide

theorem mod89_source_table_row_five :
    (mod89Digit 5, mod89Digit 6, mod89Digit 7, mod89Carry 5, mod89Carry 6,
      mod89Digit 7 - mod89Digit 6 - mod89Digit 5,
      mod89Carry 6 - 10 * mod89Carry 5) =
        (5, 9, 5, 1, 1, -9, -9) := by
  decide

theorem mod89_recurrence_divisible (n : ℕ) :
    (89 : ℤ) ∣ carryNumerator 2 (fun _ => 1) mod89Remainder n := by
  have h0 := actual_digit_balance 89 10 1 n
  have h1 := actual_digit_balance 89 10 1 (n + 1)
  change (89 : ℤ) * mod89Digit n = 10 * mod89Remainder n - mod89Remainder (n+1) at h0
  change (89 : ℤ) * mod89Digit (n+1) =
    10 * mod89Remainder (n+1) - mod89Remainder (n+2) at h1
  refine ⟨-mod89Remainder n + 9 * mod89Digit n + mod89Digit (n+1), ?_⟩
  simp only [carryNumerator, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, one_mul] 
  linear_combination -h1 - 9 * h0

theorem mod89_actual_fibonacci_recurrence (n : ℕ) :
    mod89Remainder (n + 2) ≡
      mod89Remainder (n + 1) + mod89Remainder n [ZMOD (89 : ℤ)] := by
  simpa [Finset.sum_range_succ, add_comm] using
    (carry_integral_iff_modular_recurrence 89 2 (fun _ => 1) mod89Remainder n).mp
      (mod89_recurrence_divisible n)

theorem mod89_carry_transfer_all (n : ℕ) :
    mod89Digit (n + 2) - mod89Digit (n + 1) - mod89Digit n =
      mod89Carry (n + 1) - 10 * mod89Carry n := by
  have h := integral_carries_to_digits 89 10 2 n (fun _ => 1) mod89Remainder
    mod89Digit (by decide)
    (by
      intro k
      change (89 : ℤ) * actualDigitSequence 89 10 1 k =
        10 * actualRemainderSequence 89 10 1 k -
          actualRemainderSequence 89 10 1 (k + 1)
      simpa [baseMinusShift, forwardSequenceShift] using actual_digit_balance 89 10 1 k)
    (mod89_recurrence_divisible n) (mod89_recurrence_divisible (n+1))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul] at h
  dsimp [mod89Carry]
  linear_combination h

end Continuance.NumberOcean
