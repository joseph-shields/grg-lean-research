import Continuance.ScheduledRecovery.Identities
import Mathlib.Data.Nat.Bits

/-!
# Fast doubling for the recurrence pair

The supplied PUB02 `sequence_pair` loop maintains `(A_n, A_(n+1))` while
reading the binary digits of `n` from most significant to least significant.
The arithmetic here is exact in a commutative ring, including `ZMod q`.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- The arithmetic in one iteration of the supplied `sequence_pair` loop. -/
def fastDoublingStep {R : Type*} [CommRing R] (coefficient : R)
    (pair : R × R) (bit : Bool) : R × R :=
  let even := pair.1 * (2 * pair.2 - coefficient * pair.1)
  let odd := pair.1 * pair.1 + pair.2 * pair.2
  if bit then (odd, coefficient * odd + even) else (even, odd)

/-- The odd-index doubling identity, including index zero. -/
theorem coefficient_double_odd {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) :
    recurrenceCoefficient coefficient (2 * n + 1) =
      recurrenceCoefficient coefficient n * recurrenceCoefficient coefficient n +
      recurrenceCoefficient coefficient (n + 1) *
        recurrenceCoefficient coefficient (n + 1) := by
  simpa [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    coefficient_addition coefficient n n

/-- The even-index doubling identity, including index zero. -/
theorem coefficient_double_even {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) :
    recurrenceCoefficient coefficient (2 * n) =
      recurrenceCoefficient coefficient n *
        (2 * recurrenceCoefficient coefficient (n + 1) -
          coefficient * recurrenceCoefficient coefficient n) := by
  have plusTwo :
      recurrenceCoefficient coefficient (2 * n + 2) =
        recurrenceCoefficient coefficient n * recurrenceCoefficient coefficient (n + 1) +
        recurrenceCoefficient coefficient (n + 1) *
          recurrenceCoefficient coefficient (n + 2) := by
    simpa [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      coefficient_addition coefficient n (n + 1)
  have stepN := coefficient_step coefficient n
  calc
    recurrenceCoefficient coefficient (2 * n) =
        recurrenceCoefficient coefficient (2 * n + 2) -
          coefficient * recurrenceCoefficient coefficient (2 * n + 1) := by
            rw [coefficient_step]
            ring
    _ = _ := by
      rw [plusTwo, coefficient_double_odd, stepN]
      ring

/-- The two branches produce the adjacent coefficient pair at the appended
binary digit. -/
theorem fast_doubling_step_correct {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) (bit : Bool) :
    fastDoublingStep coefficient
      (recurrenceCoefficient coefficient n,
       recurrenceCoefficient coefficient (n + 1)) bit =
      (recurrenceCoefficient coefficient (2 * n + if bit then 1 else 0),
       recurrenceCoefficient coefficient (2 * n + (if bit then 1 else 0) + 1)) := by
  cases bit with
  | false =>
      simp [fastDoublingStep, coefficient_double_even, coefficient_double_odd]
  | true =>
      simp only [ite_true, fastDoublingStep]
      apply Prod.ext
      · simp [coefficient_double_odd]
      · rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega,
          coefficient_step, coefficient_double_odd, coefficient_double_even]

/-- The index represented after appending each bit, from most significant to
least significant, to a previously processed prefix. -/
def binaryValueFrom (start : ℕ) (bits : List Bool) : ℕ :=
  bits.foldl (fun value bit => 2 * value + if bit then 1 else 0) start

/-- Every prefix of the bit stream preserves the adjacent-pair invariant. -/
theorem fast_doubling_fold_correct {R : Type*} [CommRing R]
    (coefficient : R) (bits : List Bool) (start : ℕ) :
    bits.foldl (fastDoublingStep coefficient)
      (recurrenceCoefficient coefficient start,
       recurrenceCoefficient coefficient (start + 1)) =
      (recurrenceCoefficient coefficient (binaryValueFrom start bits),
       recurrenceCoefficient coefficient (binaryValueFrom start bits + 1)) := by
  induction bits generalizing start with
  | nil => rfl
  | cons bit rest induction_hypothesis =>
      simp only [List.foldl_cons, binaryValueFrom] at *
      rw [fast_doubling_step_correct]
      exact induction_hypothesis (2 * start + if bit then 1 else 0)

/-- The literal initial `(0,1)` pair of the supplied loop. -/
def fastPairBits {R : Type*} [CommRing R]
    (coefficient : R) (bits : List Bool) : R × R :=
  bits.foldl (fastDoublingStep coefficient) (0, 1)

/-- The loop computes the recurrence pair at the integer represented by its
processed bits. -/
theorem fast_pair_bits_correct {R : Type*} [CommRing R]
    (coefficient : R) (bits : List Bool) :
    fastPairBits coefficient bits =
      (recurrenceCoefficient coefficient (binaryValueFrom 0 bits),
       recurrenceCoefficient coefficient (binaryValueFrom 0 bits + 1)) := by
  simpa [fastPairBits] using fast_doubling_fold_correct coefficient bits 0

/-- Reversing Lean's least-significant-first `Nat.bits` yields the same bit
order as Python's `bin(n)[2:]` loop. -/
theorem binary_value_bits_reverse (n : ℕ) :
    binaryValueFrom 0 n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [binaryValueFrom]
  | bit bit n nonzero induction_hypothesis =>
      rw [Nat.bits_append_bit n bit nonzero, List.reverse_cons]
      simp only [binaryValueFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← binaryValueFrom, induction_hypothesis]
      cases bit <;> simp [Nat.bit]

/-- Python's `bin(n)[2:]` has the one-character representation `"0"` at
zero; for positive inputs it reads the natural-number bits in reverse order. -/
def sourceBinaryBits (n : ℕ) : List Bool :=
  if n = 0 then [false] else n.bits.reverse

/-- The zero-digit convention and every positive bit string encode the same
natural index supplied to the loop. -/
theorem source_binary_bits_value (n : ℕ) :
    binaryValueFrom 0 (sourceBinaryBits n) = n := by
  by_cases zero : n = 0
  · subst n
    simp [sourceBinaryBits, binaryValueFrom]
  · simp [sourceBinaryBits, zero, binary_value_bits_reverse]

/-- The source-aligned bit list computes the exact adjacent pair, including
Python's explicit zero digit. -/
theorem fast_pair_source_bits_correct {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) :
    fastPairBits coefficient (sourceBinaryBits n) =
      (recurrenceCoefficient coefficient n,
       recurrenceCoefficient coefficient (n + 1)) := by
  rw [fast_pair_bits_correct, source_binary_bits_value]

/-- The complete bit loop computes `A_n` and `A_(n+1)` for every index. -/
theorem fast_pair_nat_bits_correct {R : Type*} [CommRing R]
    (coefficient : R) (n : ℕ) :
    fastPairBits coefficient n.bits.reverse =
      (recurrenceCoefficient coefficient n,
       recurrenceCoefficient coefficient (n + 1)) := by
  rw [fast_pair_bits_correct, binary_value_bits_reverse]

/-- Reducing the pair modulo `q` after every binary step yields exactly the
two recurrence coefficients modulo `q`; subtraction in the even branch is
interpreted in the residue ring. -/
theorem fast_pair_nat_bits_modulus {modulus : ℕ} [NeZero modulus]
    (coefficient n : ℕ) :
    fastPairBits (coefficient : ZMod modulus) n.bits.reverse =
      (((recurrenceCoefficient coefficient n : ℕ) : ZMod modulus),
       ((recurrenceCoefficient coefficient (n + 1) : ℕ) : ZMod modulus)) := by
  simpa only [coefficient_natCast] using
    (fast_pair_nat_bits_correct (coefficient : ZMod modulus) n)

/-- The source bit loop's optional per-step modular reduction has the exact
mathematical result on every admitted positive modulus. -/
theorem fast_pair_source_bits_modulus {modulus : ℕ} [NeZero modulus]
    (coefficient n : ℕ) :
    fastPairBits (coefficient : ZMod modulus) (sourceBinaryBits n) =
      (((recurrenceCoefficient coefficient n : ℕ) : ZMod modulus),
       ((recurrenceCoefficient coefficient (n + 1) : ℕ) : ZMod modulus)) := by
  simpa only [coefficient_natCast] using
    (fast_pair_source_bits_correct (coefficient : ZMod modulus) n)

end Continuance.ScheduledRecovery
