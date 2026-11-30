import Continuance.NumberOcean.QuadraticQuotient
import Continuance.NumberOcean.DualModular
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace Continuance.NumberOcean
open Polynomial

theorem recurrenceCoefficient_one_eq_fib (n : ℕ) :
    recurrenceCoefficient (1 : ℤ) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recurrenceCoefficient]
  | one => simp [recurrenceCoefficient]
  | more n hn hn1 =>
      rw [recurrenceCoefficient, Nat.fib_add_two, Nat.cast_add, hn, hn1]
      ring

theorem integer_quadratic_eval_iff (modulus : ℕ) (coefficient : ℤ)
    (root : ZMod modulus) :
    (∃ evaluation : AdjoinRoot (quadraticPolynomial coefficient) →+* ZMod modulus,
      evaluation (AdjoinRoot.root (quadraticPolynomial coefficient)) = root) ↔
      root ^ 2 = (coefficient : ZMod modulus) * root + 1 := by
  constructor
  · rintro ⟨evaluation, heval⟩
    have hrel := quotient_root_relation coefficient
    dsimp at hrel
    have hmap := congrArg evaluation hrel
    simpa [Algebra.smul_def, heval, pow_two, add_comm] using hmap
  · intro hroot
    have hzero : (quadraticPolynomial coefficient).eval₂
        (Int.castRingHom (ZMod modulus)) root = 0 := by
      simp only [quadraticPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_one]
      linear_combination hroot
    exact ⟨AdjoinRoot.lift (Int.castRingHom (ZMod modulus)) root hzero,
      AdjoinRoot.lift_root hzero⟩

def scalarProjection {modulus : ℕ} (root : ZMod modulus)
    (state : ZMod modulus × ZMod modulus) : ZMod modulus :=
  state.1 + root * state.2

theorem scalar_projection_discrepancy {modulus : ℕ}
    (coefficient root : ZMod modulus) (state : ZMod modulus × ZMod modulus) :
    scalarProjection root (advance coefficient state) -
        root * scalarProjection root state =
      (1 + coefficient * root - root ^ 2) * state.2 := by
  dsimp [scalarProjection, advance]
  ring

theorem scalar_projection_intertwines {modulus : ℕ}
    (coefficient root : ZMod modulus)
    (hroot : root ^ 2 = coefficient * root + 1)
    (state : ZMod modulus × ZMod modulus) :
    scalarProjection root (advance coefficient state) =
      root * scalarProjection root state := by
  have h := scalar_projection_discrepancy coefficient root state
  have hz : (1 + coefficient * root - root ^ 2) * state.2 = 0 := by
    rw [hroot]
    ring
  rw [hz] at h
  exact sub_eq_zero.mp h

def scalarProjectionFibreEquiv {modulus : ℕ} (root value : ZMod modulus) :
    {state : ZMod modulus × ZMod modulus // scalarProjection root state = value} ≃
      ZMod modulus where
  toFun state := state.val.2
  invFun last := ⟨(value - root * last, last), by simp [scalarProjection]⟩
  left_inv state := by
    apply Subtype.ext
    apply Prod.ext
    · have h := state.property
      dsimp [scalarProjection] at h
      simp only
      linear_combination -h
    · rfl
  right_inv last := rfl

theorem scalar_projection_fibre_card {modulus : ℕ} [NeZero modulus]
    (root value : ZMod modulus) :
    Nat.card {state : ZMod modulus × ZMod modulus // scalarProjection root state = value} =
      modulus := by
  have hcard := Nat.card_congr (scalarProjectionFibreEquiv root value)
  simpa [Nat.card_eq_fintype_card, ZMod.card] using hcard

theorem quadratic_evaluation_reads_pair {modulus : ℕ} (coefficient : ℤ)
    (root : ZMod modulus)
    (evaluation : AdjoinRoot (quadraticPolynomial coefficient) →+* ZMod modulus)
    (heval : evaluation (AdjoinRoot.root (quadraticPolynomial coefficient)) = root)
    (state : ℤ × ℤ) :
    evaluation (carrierToQuotient coefficient (carrierElement coefficient state)) =
      (state.1 : ZMod modulus) + root * (state.2 : ZMod modulus) := by
  rw [quotient_coordinate_expression]
  simp [heval, mul_comm]

theorem modular_pair_card (modulus : ℕ) [NeZero modulus] :
    Nat.card (ZMod modulus × ZMod modulus) = modulus ^ 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  ring

theorem fibonacci_operator_power (state : ℤ × ℤ) (n : ℕ) :
    (advance (1 : ℤ))^[n + 1] state =
      ((Nat.fib (n + 1) : ℤ) * (advance (1 : ℤ) state).1 +
        (Nat.fib n : ℤ) * state.1,
       (Nat.fib (n + 1) : ℤ) * (advance (1 : ℤ) state).2 +
        (Nat.fib n : ℤ) * state.2) := by
  simpa only [recurrenceCoefficient_one_eq_fib] using
    recurrence_operator_power (1 : ℤ) state n

end Continuance.NumberOcean
