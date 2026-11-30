import Continuance.NumberOcean.SpectralTransfer
import Continuance.NumberOcean.WordArithmetic
import Mathlib.Algebra.Polynomial.Basic

/-! Binary 1/65 spectral mirror and exact polynomial factor. Source: PUB01 lines 403–408 and 425–435. -/

namespace Continuance.NumberOcean

def binary65State (index : ZMod 12) : Fin 65 :=
  ⟨(2 ^ index.val) % 65, Nat.mod_lt _ (by decide)⟩

theorem binary65_cycle : IsDigitCycle 2 binary65State := by
  intro index
  fin_cases index <;> decide

theorem binary65_mirror (index : ZMod 12) :
    (binary65State (index + 6)).val = 65 - (binary65State index).val := by
  fin_cases index <;> decide

theorem binary65_nonzero (index : ZMod 12) :
    0 < (binary65State index).val := by
  fin_cases index <;> decide

theorem binary65_word_complement (width : ℕ) (index : ZMod 12) :
    wordValue 65 2 width (binary65State index) +
      wordValue 65 2 width (binary65State (index + 6)) = 2 ^ width - 1 := by
  have h := reflected_word_unit_base 65 2 width (binary65State index)
    (binary65_nonzero index) (by decide) (by decide)
  have heq : binary65State (index + 6) =
      ⟨65 - (binary65State index).val, by have h := binary65_nonzero index; omega⟩ :=
    Fin.ext (binary65_mirror index)
  simpa [heq] using h


theorem binary65_source_states :
    (List.range 12).map (fun n => (binary65State (n : ZMod 12)).val) =
      [1, 2, 4, 8, 16, 32, 64, 63, 61, 57, 49, 33] := by
  decide

theorem binary65_source_states_nodup :
    ((List.range 12).map (fun n => (binary65State (n : ZMod 12)).val)).Nodup := by
  rw [binary65_source_states]
  decide

noncomputable def binary65CenteredRemainder (index : ZMod 12) : ℂ :=
  (binary65State index).val - (65 : ℂ) / 2

noncomputable def binary65CenteredWord (width : ℕ) (index : ZMod 12) : ℂ :=
  (wordValue 65 2 width (binary65State index) : ℂ) -
    ((2 ^ width - 1 : ℕ) : ℂ) / 2

theorem binary65_centered_remainder_antisym (index : ZMod 12) :
    binary65CenteredRemainder (index + 6) = -binary65CenteredRemainder index := by
  have hnat : (binary65State (index + 6)).val + (binary65State index).val = 65 := by
    rw [binary65_mirror]
    omega
  have hc : ((binary65State (index + 6)).val : ℂ) +
      (binary65State index).val = 65 := by exact_mod_cast hnat
  unfold binary65CenteredRemainder
  linear_combination hc

theorem binary65_centered_word_antisym (width : ℕ) (index : ZMod 12) :
    binary65CenteredWord width (index + 6) = -binary65CenteredWord width index := by
  have hnat := binary65_word_complement width index
  have hc : (wordValue 65 2 width (binary65State index) : ℂ) +
      (wordValue 65 2 width (binary65State (index + 6)) : ℂ) =
        ((2 ^ width - 1 : ℕ) : ℂ) := by exact_mod_cast hnat
  unfold binary65CenteredWord
  linear_combination hc


theorem cycle_dft_zero_of_antisym {length : ℕ} [NeZero length]
    (signal : ZMod length → ℂ) (shift harmonic : ZMod length)
    (hanti : ∀ index, signal (index + shift) = -signal index)
    (hphase : ZMod.stdAddChar (shift * harmonic) = 1) :
    cycleDFT signal harmonic = 0 := by
  have hshift := cycle_dft_forward_shift signal shift harmonic
  have hsignal : (fun index => signal (index + shift)) = fun index => -signal index := by
    funext index
    exact hanti index
  rw [hsignal, hphase, one_mul] at hshift
  have hneg : cycleDFT (fun index => -signal index) harmonic =
      -cycleDFT signal harmonic := by
    simp [cycleDFT, ZMod.dft_apply, ← Finset.sum_neg_distrib]
  rw [hneg] at hshift
  linear_combination (-1/2 : ℂ) * hshift

theorem binary65_even_phase_one (harmonic : ZMod 12)
    (heven : Even harmonic.val) :
    ZMod.stdAddChar ((6 : ZMod 12) * harmonic) = 1 := by
  have hzero : (6 : ZMod 12) * harmonic = 0 := by
    obtain ⟨k, hk⟩ := (even_iff_two_dvd.mp heven)
    rw [← ZMod.natCast_zmod_val harmonic, hk]
    simp only [Nat.cast_mul]
    calc
      (6 : ZMod 12) * (2 * (k : ZMod 12)) = ((6 : ZMod 12) * 2) * k := by ring
      _ = 0 := by
        have h62 : (6 : ZMod 12) * 2 = 0 := by decide
        rw [h62, zero_mul]
  rw [hzero]
  simp

theorem binary65_centered_remainder_even_zero (harmonic : ZMod 12)
    (heven : Even harmonic.val) :
    cycleDFT binary65CenteredRemainder harmonic = 0 := by
  exact cycle_dft_zero_of_antisym binary65CenteredRemainder 6 harmonic
    binary65_centered_remainder_antisym (binary65_even_phase_one harmonic heven)

theorem binary65_centered_word_even_zero (width : ℕ) (harmonic : ZMod 12)
    (heven : Even harmonic.val) :
    cycleDFT (binary65CenteredWord width) harmonic = 0 := by
  exact cycle_dft_zero_of_antisym (binary65CenteredWord width) 6 harmonic
    (binary65_centered_word_antisym width) (binary65_even_phase_one harmonic heven)


def binary65StateCenteredInteger (index : ZMod 12) : ℤ :=
  2 * (binary65State index).val - 65

def binary65WordCenteredInteger (width : ℕ) (index : ZMod 12) : ℤ :=
  2 * (wordValue 65 2 width (binary65State index) : ℤ) -
    (2 ^ width - 1 : ℕ)

theorem binary65_state_integer_antisym (index : ZMod 12) :
    binary65StateCenteredInteger (index + 6) =
      -binary65StateCenteredInteger index := by
  have hnat : (binary65State (index + 6)).val + (binary65State index).val = 65 := by
    rw [binary65_mirror]
    omega
  have hint : ((binary65State (index + 6)).val : ℤ) +
      (binary65State index).val = 65 := by exact_mod_cast hnat
  unfold binary65StateCenteredInteger
  linear_combination 2 * hint

theorem binary65_word_integer_antisym (width : ℕ) (index : ZMod 12) :
    binary65WordCenteredInteger width (index + 6) =
      -binary65WordCenteredInteger width index := by
  have hnat := binary65_word_complement width index
  have hint : (wordValue 65 2 width (binary65State index) : ℤ) +
      (wordValue 65 2 width (binary65State (index + 6)) : ℤ) =
        (2 ^ width - 1 : ℕ) := by exact_mod_cast hnat
  unfold binary65WordCenteredInteger
  linear_combination 2 * hint



open Polynomial

noncomputable def firstHalfPoly (signal : ℕ → ℤ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range 6, C (signal n) * X ^ n

noncomputable def fullTwelvePoly (signal : ℕ → ℤ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range 12, C (signal n) * X ^ n

theorem full_twelve_poly_antisym_factor (signal : ℕ → ℤ)
    (hanti : ∀ n < 6, signal (n + 6) = -signal n) :
    fullTwelvePoly signal = (1 - X ^ 6) * firstHalfPoly signal := by
  unfold fullTwelvePoly firstHalfPoly
  have hsplit : (∑ n ∈ Finset.range 12, C (signal n) * X ^ n) =
      (∑ n ∈ Finset.range 6, C (signal n) * X ^ n) +
        (∑ n ∈ Finset.range 6, C (signal (n + 6)) * X ^ (n + 6)) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Finset.sum_range_add (fun n => C (signal n) * X ^ n) 6 6)
  rw [hsplit]
  have hsecond : (∑ n ∈ Finset.range 6, C (signal (n + 6)) * X ^ (n + 6)) =
      -(X ^ 6 * ∑ n ∈ Finset.range 6, C (signal n) * X ^ n) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hanti n (Finset.mem_range.mp hn)]
    simp only [map_neg, pow_add]
    ring
  rw [hsecond]
  ring



open Polynomial

theorem binary65_state_polynomial_factor :
    X ^ 6 - 1 ∣ fullTwelvePoly (fun n => binary65StateCenteredInteger (n : ZMod 12)) := by
  have hanti : ∀ n < 6, binary65StateCenteredInteger ((n + 6 : ℕ) : ZMod 12) =
      -binary65StateCenteredInteger (n : ZMod 12) := by
    intro n hn
    simpa only [Nat.cast_add, Nat.cast_ofNat] using binary65_state_integer_antisym (n : ZMod 12)
  rw [full_twelve_poly_antisym_factor _ hanti]
  refine ⟨-firstHalfPoly (fun n => binary65StateCenteredInteger (n : ZMod 12)), ?_⟩
  ring

theorem binary65_word_polynomial_factor (width : ℕ) :
    X ^ 6 - 1 ∣ fullTwelvePoly (fun n => binary65WordCenteredInteger width (n : ZMod 12)) := by
  have hanti : ∀ n < 6,
      binary65WordCenteredInteger width ((n + 6 : ℕ) : ZMod 12) =
        -binary65WordCenteredInteger width (n : ZMod 12) := by
    intro n hn
    simpa only [Nat.cast_add, Nat.cast_ofNat] using binary65_word_integer_antisym width (n : ZMod 12)
  rw [full_twelve_poly_antisym_factor _ hanti]
  refine ⟨-firstHalfPoly (fun n => binary65WordCenteredInteger width (n : ZMod 12)), ?_⟩
  ring

end Continuance.NumberOcean
