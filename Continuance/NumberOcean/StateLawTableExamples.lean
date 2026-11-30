import Continuance.NumberOcean.Onset
import Continuance.NumberOcean.Division
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

/-!
# The source's state-law table and onset examples

Source: PUB01, `sources/PUB01/source/paper.tex`, lines 142–156 and 177–195.
The table counts canonical states satisfying each comparison, including zero.
-/

namespace Continuance.NumberOcean

open Polynomial

/-- The number of canonical states on which the actual polynomial update vanishes. -/
noncomputable def polynomialZeroCount (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) : ℕ :=
  Nat.card {state : ZMod modulus // polynomialStateLaw modulus (base : ℤ) P state = 0}

/-- The table's count is the kernel count of the actual polynomial state law. -/
theorem polynomial_zero_count_eq_gcd (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) :
    polynomialZeroCount modulus base P = Int.gcd (modulus : ℤ) (P.eval (base : ℤ)) := by
  classical
  unfold polynomialZeroCount
  have hcount := (polynomial_state_counts modulus (base : ℤ) P).1
  simpa [polynomial_state_law_as_reading] using hcount

/-- The zero-after-n-steps row of the manuscript's table. -/
theorem zero_after_steps_count (modulus base steps : ℕ) [NeZero modulus] :
    polynomialZeroCount modulus base (X ^ steps) = Nat.gcd modulus (base ^ steps) := by
  rw [polynomial_zero_count_eq_gcd]
  simp only [eval_pow, eval_X]
  rw [← Int.natCast_pow, Int.gcd_natCast_natCast]

/-- The return-after-n-steps row counts periods dividing n, including zero. -/
theorem return_after_steps_count (modulus base steps : ℕ) [NeZero modulus] :
    polynomialZeroCount modulus base (X ^ steps - 1) =
      Int.gcd (modulus : ℤ) ((base : ℤ) ^ steps - 1) := by
  rw [polynomial_zero_count_eq_gcd]
  simp

/-- The additive-mirror-after-n-steps row of the source table. -/
theorem mirror_after_steps_count (modulus base steps : ℕ) [NeZero modulus] :
    polynomialZeroCount modulus base (X ^ steps + 1) =
      Nat.gcd modulus (base ^ steps + 1) := by
  rw [polynomial_zero_count_eq_gcd]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  have hcast : ((base ^ steps + 1 : ℕ) : ℤ) =
      ((base : ℤ) ^ steps + 1) := by norm_cast
  rw [← hcast, Int.gcd_natCast_natCast]

/-- The first table row means the state has actually reached zero. -/
theorem zero_row_iff_iterate_zero (modulus base steps : ℕ) [NeZero modulus]
    (state : ZMod modulus) :
    polynomialStateLaw modulus (base : ℤ) (X ^ steps) state = 0 ↔
      (modularSuccessor modulus (base : ℤ))^[steps] state = 0 := by
  rw [polynomial_state_law_eval, modular_successor_iterate]
  simp

/-- The second row means return to the same state, not necessarily first return. -/
theorem return_row_iff_iterate_eq (modulus base steps : ℕ) [NeZero modulus]
    (state : ZMod modulus) :
    polynomialStateLaw modulus (base : ℤ) (X ^ steps - 1) state = 0 ↔
      (modularSuccessor modulus (base : ℤ))^[steps] state = state := by
  rw [polynomial_state_law_eval, modular_successor_iterate]
  simp only [eval_sub, eval_pow, eval_X, eval_one, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast, Int.cast_one, sub_mul, one_mul, sub_eq_zero]

/-- The third row means arrival at the additive mirror. -/
theorem mirror_row_iff_iterate_neg (modulus base steps : ℕ) [NeZero modulus]
    (state : ZMod modulus) :
    polynomialStateLaw modulus (base : ℤ) (X ^ steps + 1) state = 0 ↔
      (modularSuccessor modulus (base : ℤ))^[steps] state = -state := by
  rw [polynomial_state_law_eval, modular_successor_iterate]
  simp only [eval_add, eval_pow, eval_X, eval_one, Int.cast_add, Int.cast_pow,
    Int.cast_natCast, Int.cast_one, add_mul, one_mul, add_eq_zero_iff_eq_neg]

/-- A counted return may occur at any multiple of the least period. -/
theorem return_period_divides_steps (modulus base steps : ℕ) [NeZero modulus]
    (state : ZMod modulus) :
    (modularSuccessor modulus (base : ℤ))^[steps] state = state ↔
      Function.minimalPeriod (modularSuccessor modulus (base : ℤ)) state ∣ steps :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- The zero state satisfies every polynomial comparison in the table. -/
theorem zero_satisfies_every_state_law (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) :
    polynomialStateLaw modulus (base : ℤ) P (0 : ZMod modulus) = 0 := by
  rw [polynomial_state_law_eval]
  simp

/-- The degree-one comparison `T - βI` is always available, although other
low-coefficient descriptions may be more useful. -/
theorem linear_state_law_zero (modulus base : ℕ) [NeZero modulus]
    (state : ZMod modulus) :
    polynomialStateLaw modulus (base : ℤ) (X - C (base : ℤ)) state = 0 := by
  rw [polynomial_state_law_eval]
  simp

/-- The concrete quadratic comparison used in the paper's three examples. -/
noncomputable def fibonacciComparison : ℤ[X] := X ^ 2 - X - 1

/-- The printed integer polynomial identity at base ten. -/
theorem fibonacci_comparison_identity :
    fibonacciComparison = (X - C 10) * (X + C 9) + C 89 := by
  unfold fibonacciComparison
  norm_num
  ring

/-- Evaluation gives the residual 89, including its exact integer sign. -/
theorem fibonacci_comparison_eval : fibonacciComparison.eval 10 = 89 := by
  norm_num [fibonacciComparison]

/-- The comparison is exact on every state modulo 89. -/
theorem modulo89_fibonacci_law (state : ZMod 89) :
    polynomialStateLaw 89 10 fibonacciComparison state = 0 := by
  rw [polynomial_state_law_eval, fibonacci_comparison_eval]
  have hzero : (89 : ZMod 89) = 0 := by decide
  simp [hzero]

/-- The printed two-predecessor state identity holds from index zero modulo 89. -/
theorem modulo89_fibonacci_recurrence (state : ZMod 89) :
    (modularSuccessor 89 10)^[2] state =
      modularSuccessor 89 10 state + state := by
  have hscalar : (10 : ZMod 89) ^ 2 = 10 + 1 := by decide
  simp only [modular_successor_iterate, modularSuccessor]
  change (10 : ZMod 89) ^ 2 * state =
    (10 : ZMod 89) * state + state
  rw [hscalar]
  ring

/-- In modulus 178, the comparison fails at the stated initial state. -/
theorem modulo178_initial_comparison_fails :
    polynomialStateLaw 178 10 fibonacciComparison (1 : ZMod 178) ≠ 0 := by
  rw [polynomial_state_law_eval, fibonacci_comparison_eval]
  decide

/-- The source's first-step divisor is exactly two modulo 178. -/
theorem modulo178_onset_divisor :
    sourceOnsetDivisor 178 10 fibonacciComparison (1 : ZMod 178) = 2 := by
  unfold sourceOnsetDivisor
  change 178 / Int.gcd (178 : ℤ)
    (fibonacciComparison.eval (10 : ℤ) * ((1 : ZMod 178).val : ℤ)) = 2
  rw [fibonacci_comparison_eval]
  decide +kernel

/-- The source's first-step divisor is exactly three modulo 267. -/
theorem modulo267_onset_divisor :
    sourceOnsetDivisor 267 10 fibonacciComparison (1 : ZMod 267) = 3 := by
  unfold sourceOnsetDivisor
  change 267 / Int.gcd (267 : ℤ)
    (fibonacciComparison.eval (10 : ℤ) * ((1 : ZMod 267).val : ℤ)) = 3
  rw [fibonacci_comparison_eval]
  decide +kernel

/-- Every modulo-178 input has an even canonical successor. -/
theorem modulo178_successors_even (state : ℕ) :
    Even (successor 178 10 state) := by
  rw [even_iff_two_dvd]
  apply Nat.dvd_of_mod_eq_zero
  change ((10 * state) % 178) % 2 = 0
  rw [Nat.mod_mod_of_dvd (10 * state) (by decide : 2 ∣ 178)]
  omega

/-- Even retained remainders make the residual 89 disappear modulo 178. -/
theorem modulo178_even_residual_divides (remainder : ℕ)
    (heven : Even remainder) :
    178 ∣ 89 * remainder := by
  obtain ⟨half, hhalf⟩ := (even_iff_two_dvd.mp heven)
  refine ⟨half, ?_⟩
  rw [hhalf]
  ring

/-- The source divisibility assertion holds on every trajectory after one step. -/
theorem modulo178_residual_divides_later (state steps : ℕ)
    (hsteps : 1 ≤ steps) :
    178 ∣ 89 * ((successor 178 10)^[steps] state) := by
  obtain ⟨later, rfl⟩ := Nat.exists_eq_add_of_le hsteps
  rw [show 1 + later = later + 1 by omega, Function.iterate_succ_apply']
  exact modulo178_even_residual_divides _
    (modulo178_successors_even ((successor 178 10)^[later] state))

/-- The source figure's seven displayed states are exact update values. -/
theorem modulo178_displayed_path :
    successor 178 10 1 = 10 ∧
    successor 178 10 10 = 100 ∧
    successor 178 10 100 = 110 ∧
    successor 178 10 110 = 32 ∧
    successor 178 10 32 = 142 ∧
    successor 178 10 142 = 174 := by
  decide

/-- The comparison first holds at step one on the stated modulo-178 orbit. -/
theorem modulo178_first_valid_step (steps : ℕ) :
    polynomialStateLaw 178 10 fibonacciComparison
      ((modularSuccessor 178 10)^[steps] (1 : ZMod 178)) = 0 ↔ 1 ≤ steps := by
  have hsupport :
      (sourceOnsetDivisor 178 10 fibonacciComparison (1 : ZMod 178)).primeFactors ⊆
        (10 : ℕ).primeFactors := by
    rw [modulo178_onset_divisor]
    decide +kernel
  have h := polynomial_first_valid_step_threshold 178 10 (by decide)
    fibonacciComparison (1 : ZMod 178) hsupport steps
  rw [modulo178_onset_divisor] at h
  have hfirst : firstDividingExponent 2 10 = 1 := by decide +kernel
  simpa [hfirst] using h

/-- Every modulo-178 trajectory obeys the two-predecessor recurrence from
index one onward; the state before that index need not obey it. -/
theorem modulo178_recurrence_after_first (state : ZMod 178) (steps : ℕ)
    (hsteps : 1 ≤ steps) :
    (modularSuccessor 178 10)^[steps + 2] state =
      (modularSuccessor 178 10)^[steps + 1] state +
        (modularSuccessor 178 10)^[steps] state := by
  have hkey : (((10 : ZMod 178) ^ 2 - 10 - 1) * 10) = 0 := by decide
  obtain ⟨later, rfl⟩ := Nat.exists_eq_add_of_le hsteps
  have hvanish :
      (((10 : ZMod 178) ^ 2 - 10 - 1) * 10 ^ (1 + later)) = 0 := by
    calc
      (((10 : ZMod 178) ^ 2 - 10 - 1) * 10 ^ (1 + later)) =
          (((10 : ZMod 178) ^ 2 - 10 - 1) * 10) * 10 ^ later := by
            rw [pow_add, pow_one]
            ring
      _ = 0 := by rw [hkey]; simp
  have hscalar : (10 : ZMod 178) ^ ((1 + later) + 2) =
      (10 : ZMod 178) ^ ((1 + later) + 1) +
        (10 : ZMod 178) ^ (1 + later) := by
    calc
      (10 : ZMod 178) ^ ((1 + later) + 2) =
          (10 : ZMod 178) ^ 2 * 10 ^ (1 + later) := by
            rw [pow_add]
            ring
      _ = (((10 : ZMod 178) ^ 2 - 10 - 1) * 10 ^ (1 + later)) +
            10 * 10 ^ (1 + later) + 10 ^ (1 + later) := by ring
      _ = (10 : ZMod 178) ^ ((1 + later) + 1) +
            10 ^ (1 + later) := by
              rw [hvanish]
              simp [pow_succ, mul_comm]
  simp only [modular_successor_iterate]
  change (10 : ZMod 178) ^ ((1 + later) + 2) * state =
    (10 : ZMod 178) ^ ((1 + later) + 1) * state +
      (10 : ZMod 178) ^ (1 + later) * state
  rw [hscalar]
  ring

/-- No finite step can make the comparison true on the stated modulo-267 orbit. -/
theorem modulo267_no_valid_step (steps : ℕ) :
    polynomialStateLaw 267 10 fibonacciComparison
      ((modularSuccessor 267 10)^[steps] (1 : ZMod 267)) ≠ 0 := by
  intro hvalid
  have hexists : ∃ n : ℕ,
      polynomialStateLaw 267 10 fibonacciComparison
        ((modularSuccessor 267 10)^[n] (1 : ZMod 267)) = 0 :=
    ⟨steps, hvalid⟩
  have hsupport := (polynomial_first_valid_step_exists 267 10 (by decide)
    fibonacciComparison (1 : ZMod 267)).mp hexists
  rw [modulo267_onset_divisor] at hsupport
  have himpossible : ¬ ((3 : ℕ).primeFactors ⊆ (10 : ℕ).primeFactors) := by
    decide +kernel
  exact himpossible hsupport

end Continuance.NumberOcean
