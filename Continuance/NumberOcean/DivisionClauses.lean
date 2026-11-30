import Continuance.NumberOcean.WordArithmetic

/-! # Canonical division and state/quotient distinction

Source: frozen PUB01, lines 45–55, 70, 74–78. Existing division and word
results are reused; this module checks the remaining exact clauses.
-/

namespace Continuance.NumberOcean

theorem canonical_division_unique (modulus value firstQuot firstRem secondQuot secondRem : ℕ)
    (hpos : 0 < modulus) (hfirst : value = modulus * firstQuot + firstRem)
    (hsecond : value = modulus * secondQuot + secondRem)
    (hrfirst : firstRem < modulus) (hrsecond : secondRem < modulus) :
    firstQuot = secondQuot ∧ firstRem = secondRem := by
  have hqfirst : value / modulus = firstQuot := by
    rw [hfirst]
    simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt hrfirst]
  have hqsecond : value / modulus = secondQuot := by
    rw [hsecond]
    simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt hrsecond]
  have hrfirst' : value % modulus = firstRem := by
    rw [hfirst]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hrfirst]
  have hrsecond' : value % modulus = secondRem := by
    rw [hsecond]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hrsecond]
  exact ⟨hqfirst.symm.trans hqsecond, hrfirst'.symm.trans hrsecond'⟩

theorem digit_lt_base (modulus base state : ℕ) (hmodulus : 0 < modulus)
    (hbase : 0 < base) (hstate : state < modulus) :
    emittedQuotient modulus base state < base := by
  unfold emittedQuotient
  apply (Nat.div_lt_iff_lt_mul hmodulus).2
  exact Nat.mul_lt_mul_of_pos_left hstate hbase

theorem quotient_not_additive (modulus base : ℕ)
    (hmodulus : 2 ≤ modulus) (hbase : 2 ≤ base) :
    emittedQuotient modulus base (((modulus - 1) + 1) % modulus) ≠
      emittedQuotient modulus base (modulus - 1) +
        emittedQuotient modulus base 1 := by
  have hpositive : 0 < modulus := by omega
  have hsmall : modulus ≤ 2 * (modulus - 1) := by omega
  have hmul : 2 * (modulus - 1) ≤ base * (modulus - 1) :=
    Nat.mul_le_mul_right (modulus - 1) hbase
  have hq : 0 < emittedQuotient modulus base (modulus - 1) := by
    unfold emittedQuotient
    exact Nat.div_pos (by omega) hpositive
  have hzero : ((modulus - 1) + 1) % modulus = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ modulus)]
    exact Nat.mod_self modulus
  rw [hzero]
  simp only [emittedQuotient, mul_zero, Nat.zero_div]
  simp only [emittedQuotient] at hq
  have hnonneg : 0 ≤ (base * 1) / modulus := Nat.zero_le _
  omega

/-- Any canonical input's residue is its actual `ZMod` state. -/
theorem input_residue_state (modulus numerator : ℕ) :
    ((numerator % modulus : ℕ) : ZMod modulus) = (numerator : ZMod modulus) := by
  simp

/-- The same starting-state rule for an integer numerator, including negative inputs. -/
theorem integer_input_residue_state (modulus : ℕ) (numerator : ℤ) :
    ((numerator % modulus : ℤ) : ZMod modulus) = (numerator : ZMod modulus) :=
  ZMod.intCast_mod numerator modulus

/-- A word's integer value always fits in its declared base width. -/
theorem word_value_fits_width (modulus base width : ℕ)
    (state : Fin modulus) (hbase : 0 < base) :
    wordValue modulus base width state < base ^ width := by
  exact digit_lt_base modulus (base ^ width) state.val
    (lt_of_le_of_lt (Nat.zero_le _) state.isLt) (pow_pos hbase width) state.isLt

end Continuance.NumberOcean
