import Continuance.NumberOcean.Binary65Spectral
import Mathlib.Tactic

/-! PUB01 lines 437–441: explicit periodic digit inverse and decimation caveat. -/

namespace Continuance.NumberOcean

variable {length modulus : ℕ} [NeZero length] [NeZero modulus]

def periodicDigits (base : ℕ) (states : ZMod length → Fin modulus)
    (index : ZMod length) : ℕ := wordValue modulus base 1 (states index)

def digitWindow (base count : ℕ) (states : ZMod length → Fin modulus)
    (index : ZMod length) : ℕ :=
  ∑ j ∈ Finset.range count,
    base ^ (count - 1 - j) * periodicDigits base states (index + (j : ZMod length))

omit [NeZero length] [NeZero modulus] in
theorem digit_window_succ (base count : ℕ) (states : ZMod length → Fin modulus)
    (index : ZMod length) :
    digitWindow base (count + 1) states index =
      base * digitWindow base count states index +
        periodicDigits base states (index + (count : ZMod length)) := by
  simp only [digitWindow, Finset.sum_range_succ]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have heq : count + 1 - 1 - j = (count - 1 - j) + 1 := by omega
    rw [heq, pow_succ]
    ring
  · simp

omit [NeZero length] [NeZero modulus] in
theorem digit_window_is_word (base count : ℕ) (states : ZMod length → Fin modulus)
    (hcycle : IsDigitCycle base states) (index : ZMod length) :
    digitWindow base count states index = wordValue modulus base count (states index) := by
  induction count with
  | zero => simp [digitWindow, wordValue, emittedQuotient, Nat.div_eq_of_lt (states index).isLt]
  | succ count ih =>
      rw [digit_window_succ, ih]
      have hblock := digit_cycle_is_block_cycle base count states hcycle index
      have hconcat := word_concatenation modulus base count 1 (states index)
      rw [← hblock] at hconcat
      simpa [periodicDigits, pow_one] using hconcat.symm


omit [NeZero modulus] in
theorem periodic_digit_inverse (base : ℕ) (hbase : 1 < base)
    (states : ZMod length → Fin modulus) (hcycle : IsDigitCycle base states)
    (index : ZMod length) :
    ((states index).val : ℚ) =
      (modulus : ℚ) / ((base : ℚ) ^ length - 1) *
        (digitWindow base length states index : ℚ) := by
  have hblock := digit_cycle_is_block_cycle base length states hcycle index
  have hnat := word_balance modulus base length (states index)
  rw [← hblock] at hnat
  have hperiod : index + (length : ZMod length) = index := by simp
  rw [hperiod, ← digit_window_is_word base length states hcycle index] at hnat
  have hq : (modulus : ℚ) * (digitWindow base length states index : ℚ) +
      ((states index).val : ℚ) =
        (base : ℚ) ^ length * ((states index).val : ℚ) := by
    exact_mod_cast hnat
  have hpow : 1 < base ^ length := one_lt_pow' hbase (NeZero.ne length)
  have hpowq : (1 : ℚ) < (base : ℚ) ^ length := by exact_mod_cast hpow
  have hden : (base : ℚ) ^ length - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [hq]


/-- Every-second sampling of the twelve-cycle revisits a position after six samples. -/
theorem binary65_even_sample_period_six (index : ZMod 12) :
    binary65State (2 * (index + 6)) = binary65State (2 * index) := by
  have h : (2 : ZMod 12) * 6 = 0 := by decide
  congr 1
  calc
    (2 : ZMod 12) * (index + 6) = 2 * index + 2 * 6 := by ring
    _ = 2 * index := by rw [h, add_zero]

/-- Frequencies differing by six agree at all every-second sample positions. -/
theorem binary65_even_sample_alias (index harmonic : ZMod 12) :
    ZMod.stdAddChar (-(2 * index * (harmonic + 6))) =
      ZMod.stdAddChar (-(2 * index * harmonic)) := by
  have h : (2 : ZMod 12) * 6 = 0 := by decide
  congr 1
  calc
    -(2 * index * (harmonic + 6)) = -(2 * index * harmonic) - (2 * 6) * index := by ring
    _ = -(2 * index * harmonic) := by rw [h, zero_mul, sub_zero]


/-- The six distinct states seen at even positions of the source cycle. -/
theorem binary65_even_sample_states :
    (List.range 6).map (fun n => (binary65State (2 * (n : ZMod 12))).val) =
      [1, 4, 16, 64, 61, 49] := by
  decide

theorem binary65_even_sample_states_nodup :
    ((List.range 6).map (fun n => (binary65State (2 * (n : ZMod 12))).val)).Nodup := by
  rw [binary65_even_sample_states]
  decide

end Continuance.NumberOcean
