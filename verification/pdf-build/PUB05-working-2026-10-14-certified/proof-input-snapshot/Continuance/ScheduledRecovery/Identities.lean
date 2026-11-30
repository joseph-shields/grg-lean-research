import Continuance.NumberOcean.QuadraticCarrier
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# Recurrence and sampling identities

Source: PUB02, Lemma 2.1. Matrix identities hold over any commutative ring.
The gcd argument uses nonnegative integer coefficients and is transported
to the manuscript's positive integer coefficient by the natural-number cast.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

@[simp] theorem coefficient_zero {R : Type*} [Semiring R] (coefficient : R) :
    recurrenceCoefficient coefficient 0 = 0 := rfl

@[simp] theorem coefficient_one {R : Type*} [Semiring R] (coefficient : R) :
    recurrenceCoefficient coefficient 1 = 1 := rfl

/-- The recurrence equation, without unfolding terms at unknown indices. -/
theorem coefficient_step {R : Type*} [Semiring R] (coefficient : R) (n : ℕ) :
    recurrenceCoefficient coefficient (n + 2) =
      coefficient * recurrenceCoefficient coefficient (n + 1) +
        recurrenceCoefficient coefficient n := rfl

/-- Changing the coefficient ring preserves every recurrence term. -/
theorem coefficient_map {R S : Type*} [Semiring R] [Semiring S]
    (hom : R →+* S) (coefficient : R) (n : ℕ) :
    hom (recurrenceCoefficient coefficient n) =
      recurrenceCoefficient (hom coefficient) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n first second =>
      simp only [coefficient_step, map_add, map_mul, first, second]

/-- Addition of indices expressed using neighbouring recurrence terms. -/
theorem coefficient_addition {R : Type*} [CommSemiring R]
    (coefficient : R) (m n : ℕ) :
    recurrenceCoefficient coefficient (m + n + 1) =
      recurrenceCoefficient coefficient m * recurrenceCoefficient coefficient n +
      recurrenceCoefficient coefficient (m + 1) * recurrenceCoefficient coefficient (n + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n induction_hypothesis =>
      rw [show m + (n + 1) + 1 = (m + 1) + n + 1 by omega,
        induction_hypothesis (m + 1)]
      simp only [coefficient_step]
      ring

/-- Adjacent recurrence terms are coprime for every natural coefficient. -/
theorem coefficient_adjacent_coprime (coefficient n : ℕ) :
    Nat.Coprime (recurrenceCoefficient coefficient n)
      (recurrenceCoefficient coefficient (n + 1)) := by
  induction n with
  | zero => simp
  | succ n induction_hypothesis =>
      simp only [coefficient_step,
        Nat.Coprime, Nat.gcd_mul_right_add_right]
      exact induction_hypothesis.symm

/-- Subtracting one index from another preserves the gcd of their terms. -/
theorem coefficient_gcd_add (coefficient m n : ℕ) :
    Nat.gcd (recurrenceCoefficient coefficient m) (recurrenceCoefficient coefficient (n + m)) =
      Nat.gcd (recurrenceCoefficient coefficient m) (recurrenceCoefficient coefficient n) := by
  rcases Nat.eq_zero_or_pos n with rfl | positive
  · simp
  have predecessor := Nat.succ_pred_eq_of_pos positive
  rw [← predecessor, Nat.succ_eq_add_one]
  calc
    _ = Nat.gcd (recurrenceCoefficient coefficient m)
        (recurrenceCoefficient coefficient n.pred * recurrenceCoefficient coefficient m +
         recurrenceCoefficient coefficient (n.pred + 1) *
           recurrenceCoefficient coefficient (m + 1)) := by
      rw [← coefficient_addition coefficient n.pred m]
      congr 2
      omega
    _ = Nat.gcd (recurrenceCoefficient coefficient m)
        (recurrenceCoefficient coefficient (n.pred + 1) *
          recurrenceCoefficient coefficient (m + 1)) := by
      rw [add_comm, Nat.gcd_add_mul_right_right]
    _ = _ := Nat.Coprime.gcd_mul_right_cancel_right _
      (coefficient_adjacent_coprime coefficient m).symm

/-- Removing an arbitrary multiple of an index preserves the term gcd. -/
theorem coefficient_gcd_add_multiple (coefficient m n : ℕ) : ∀ k,
    Nat.gcd (recurrenceCoefficient coefficient m)
      (recurrenceCoefficient coefficient (n + k * m)) =
        Nat.gcd (recurrenceCoefficient coefficient m) (recurrenceCoefficient coefficient n)
  | 0 => by simp
  | k + 1 => by
      rw [← coefficient_gcd_add_multiple coefficient m n k,
        add_mul, ← add_assoc, one_mul, coefficient_gcd_add]

/-- Strong divisibility, including both zero-index cases. -/
theorem coefficient_strong_divisibility (coefficient m n : ℕ) :
    Nat.gcd (recurrenceCoefficient coefficient m) (recurrenceCoefficient coefficient n) =
      recurrenceCoefficient coefficient (Nat.gcd m n) := by
  symm
  induction m, n using Nat.gcd.induction with
  | H0 => simp
  | H1 m n _ induction_hypothesis =>
      rw [← Nat.gcd_rec m n] at induction_hypothesis
      conv_rhs => rw [← Nat.mod_add_div' n m]
      rwa [coefficient_gcd_add_multiple coefficient m (n % m) (n / m),
        Nat.gcd_comm (recurrenceCoefficient coefficient m) _]

/-- Natural recurrence terms cast exactly to the same recurrence in a ring. -/
theorem coefficient_natCast {R : Type*} [Semiring R] (coefficient n : ℕ) :
    ((recurrenceCoefficient coefficient n : ℕ) : R) =
      recurrenceCoefficient (coefficient : R) n :=
  coefficient_map (Nat.castRingHom R) coefficient n

/-- The integer-coefficient statement, with the gcd cast back into the integers. -/
theorem coefficient_integer_strong_divisibility (coefficient : ℤ)
    (nonnegative : 0 ≤ coefficient) (m n : ℕ) :
    (Int.gcd (recurrenceCoefficient coefficient m)
      (recurrenceCoefficient coefficient n) : ℤ) =
        recurrenceCoefficient coefficient (Nat.gcd m n) := by
  have cast : (coefficient.toNat : ℤ) = coefficient := Int.toNat_of_nonneg nonnegative
  have terms (index : ℕ) : recurrenceCoefficient coefficient index =
      ((recurrenceCoefficient coefficient.toNat index : ℕ) : ℤ) := by
    rw [coefficient_natCast, cast]
  rw [terms m, terms n, Int.gcd_natCast_natCast,
    coefficient_strong_divisibility, terms (Nat.gcd m n)]

/-- The manuscript's two-register update matrix. -/
def updateMatrix {R : Type*} [Semiring R] (coefficient : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, coefficient]

/-- The entries of every positive matrix power. -/
theorem update_matrix_power {R : Type*} [CommRing R] (coefficient : R) (n : ℕ) :
    updateMatrix coefficient ^ (n + 1) =
      !![recurrenceCoefficient coefficient n, recurrenceCoefficient coefficient (n + 1);
         recurrenceCoefficient coefficient (n + 1), recurrenceCoefficient coefficient (n + 2)] := by
  induction n with
  | zero => simp [updateMatrix, coefficient_step]
  | succ n induction_hypothesis =>
      rw [pow_succ, induction_hypothesis,
        updateMatrix, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coefficient_step] <;> ring

/-- The matrix form of the positive operator-power identity. -/
theorem update_matrix_operator_power {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) :
    updateMatrix coefficient ^ (n + 1) =
      recurrenceCoefficient coefficient (n + 1) • updateMatrix coefficient +
        recurrenceCoefficient coefficient n • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [update_matrix_power]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [updateMatrix, coefficient_step]
  all_goals ring

/-- Two sampling rows, with the first-coordinate sensor applied after each power. -/
def samplingRows {R : Type*} [CommRing R] (coefficient : R) (first second : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  !![(updateMatrix coefficient ^ first) 0 0, (updateMatrix coefficient ^ first) 0 1;
     (updateMatrix coefficient ^ second) 0 0, (updateMatrix coefficient ^ second) 0 1]

/-- Both rows share the initial power on the right. -/
theorem sampling_rows_factor {R : Type*} [CommRing R]
    (coefficient : R) (first lag : ℕ) :
    samplingRows coefficient first (lag + first) =
      samplingRows coefficient 0 lag * updateMatrix coefficient ^ first := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [samplingRows, pow_add, Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant for an initial reading and a reading after a positive lag. -/
theorem initial_sampling_determinant {R : Type*} [CommRing R]
    (coefficient : R) (lag : ℕ) :
    Matrix.det (samplingRows coefficient 0 (lag + 1)) =
      recurrenceCoefficient coefficient (lag + 1) := by
  simp [samplingRows, update_matrix_power, Matrix.det_fin_two_of]

/-- Every update reverses the sign of a two-row determinant. -/
theorem sampling_determinant_offset {R : Type*} [CommRing R]
    (coefficient : R) (first lag : ℕ) :
    Matrix.det (samplingRows coefficient first (lag + 1 + first)) =
      (-1 : R) ^ first * recurrenceCoefficient coefficient (lag + 1) := by
  rw [sampling_rows_factor, Matrix.det_mul, initial_sampling_determinant, Matrix.det_pow]
  have determinant : Matrix.det (updateMatrix coefficient) = -1 := by
    simp [updateMatrix, Matrix.det_fin_two_of]
  rw [determinant, mul_comm]

/-- The exact determinant at arbitrary increasing acquisition indices. -/
theorem sampling_determinant {R : Type*} [CommRing R]
    (coefficient : R) (first second : ℕ) (increasing : first < second) :
    Matrix.det (samplingRows coefficient first second) =
      (-1 : R) ^ first * recurrenceCoefficient coefficient (second - first) := by
  have positive : second - first ≠ 0 := by omega
  obtain ⟨lag, gap⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have index : second = lag + 1 + first := by omega
  rw [index, Nat.add_sub_cancel_right]
  exact sampling_determinant_offset coefficient first lag

end Continuance.ScheduledRecovery
