import Continuance.NumberOcean.WordRecovery
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Sliding words on a complete periodic remainder cycle

Source: PUB01, Theorem 9. The cycle is indexed by `ZMod length`, so every
index is circular. The word is read at every original index.
-/

namespace Continuance.NumberOcean

open Finset

variable {length modulus : ℕ} [NeZero length] [NeZero modulus]

/-- The manuscript's unnormalized, negative-exponent discrete Fourier transform. -/
noncomputable def cycleDFT (signal : ZMod length → ℂ) (harmonic : ZMod length) : ℂ :=
  ZMod.dft signal harmonic

/-- A forward circular shift gives the positive Fourier phase. -/
theorem cycle_dft_forward_shift (signal : ZMod length → ℂ)
    (shift harmonic : ZMod length) :
    cycleDFT (fun index => signal (index + shift)) harmonic =
      ZMod.stdAddChar (shift * harmonic) * cycleDFT signal harmonic := by
  unfold cycleDFT
  rw [ZMod.dft_apply, ZMod.dft_apply]
  calc
    (∑ index : ZMod length,
        ZMod.stdAddChar (-(index * harmonic)) * signal (index + shift)) =
      ∑ index : ZMod length,
        ZMod.stdAddChar (-((index - shift) * harmonic)) * signal index := by
          apply Fintype.sum_equiv (Equiv.addRight shift)
          intro index
          simp
    _ = ∑ index : ZMod length,
          ZMod.stdAddChar (shift * harmonic) *
            (ZMod.stdAddChar (-(index * harmonic)) * signal index) := by
          apply Finset.sum_congr rfl
          intro index _
          rw [show -((index - shift) * harmonic) =
              shift * harmonic + -(index * harmonic) by ring,
            AddChar.map_add_eq_mul]
          ring
    _ = ZMod.stdAddChar (shift * harmonic) *
          ∑ index : ZMod length,
            ZMod.stdAddChar (-(index * harmonic)) * signal index := by
          rw [Finset.mul_sum]

/-- A circular remainder sequence obeying the actual whole-block update. -/
def IsBlockCycle (base width : ℕ) (states : ZMod length → Fin modulus) : Prop :=
  ∀ index, states (index + (width : ZMod length)) =
    wordSuccessor modulus base width (states index)

/-- A pure remainder cycle under the source's one-digit update. -/
def IsDigitCycle (base : ℕ) (states : ZMod length → Fin modulus) : Prop :=
  ∀ index, states (index + 1) = wordSuccessor modulus base 1 (states index)

omit [NeZero length] [NeZero modulus] in
/-- Iterating a one-digit cycle gives the required whole-block cycle identity. -/
theorem digit_cycle_is_block_cycle (base width : ℕ)
    (states : ZMod length → Fin modulus)
    (hcycle : IsDigitCycle base states) : IsBlockCycle base width states := by
  intro index
  induction width with
  | zero =>
      apply Fin.ext
      simp [wordSuccessor, successor, Nat.mod_eq_of_lt (states index).isLt]
  | succ width ih =>
      have hstep : states (index + ((width + 1 : ℕ) : ZMod length)) =
          wordSuccessor modulus base 1 (states (index + (width : ZMod length))) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          hcycle (index + (width : ZMod length))
      rw [hstep, ih]
      apply Fin.ext
      change successor modulus (base ^ 1)
          (successor modulus (base ^ width) (states index).val) =
        successor modulus (base ^ (width + 1)) (states index).val
      rw [pow_one, successor_composition]
      simp only [pow_succ]
      rw [Nat.mul_comm base (base ^ width)]

/-- The retained remainder signal, as a complex-valued periodic sequence. -/
def remainderSignal (states : ZMod length → Fin modulus) : ZMod length → ℂ :=
  fun index => (states index).val

/-- The printed sliding word at every original index of the cycle. -/
def slidingWordSignal (base width : ℕ)
    (states : ZMod length → Fin modulus) : ZMod length → ℂ :=
  fun index => wordValue modulus base width (states index)

omit [NeZero length] [NeZero modulus] in
/-- Actual quotient and successor give the source's pointwise signal identity. -/
theorem sliding_word_pointwise_balance (base width : ℕ)
    (states : ZMod length → Fin modulus)
    (hcycle : IsBlockCycle base width states) (index : ZMod length) :
    (modulus : ℂ) * slidingWordSignal base width states index =
      (base ^ width : ℂ) * remainderSignal states index -
        remainderSignal states (index + (width : ZMod length)) := by
  have hnat := word_balance modulus base width (states index)
  rw [← hcycle index] at hnat
  have hcast : (modulus : ℂ) * slidingWordSignal base width states index +
      remainderSignal states (index + (width : ZMod length)) =
        (base ^ width : ℂ) * remainderSignal states index := by
    simpa only [slidingWordSignal, remainderSignal] using
      (by exact_mod_cast hnat :
        (modulus : ℂ) * (wordValue modulus base width (states index) : ℂ) +
          ((states (index + (width : ZMod length))).val : ℂ) =
            (base ^ width : ℂ) * ((states index).val : ℂ))
  exact (eq_sub_iff_add_eq).2 hcast

/-- The source Fourier multiplier for every harmonic of the complete cycle. -/
theorem sliding_word_dft_multiplier (base width : ℕ)
    (states : ZMod length → Fin modulus)
    (hcycle : IsBlockCycle base width states) (harmonic : ZMod length) :
    cycleDFT (slidingWordSignal base width states) harmonic =
      (((base ^ width : ℂ) - ZMod.stdAddChar
        ((width : ZMod length) * harmonic)) / (modulus : ℂ)) *
        cycleDFT (remainderSignal states) harmonic := by
  let word := slidingWordSignal base width states
  let remainder := remainderSignal states
  have htime : (modulus : ℂ) • word =
      (base ^ width : ℂ) • remainder -
        (fun index => remainder (index + (width : ZMod length))) := by
    funext index
    exact sliding_word_pointwise_balance base width states hcycle index
  have hfreq := congrArg
    (fun signal : ZMod length → ℂ => cycleDFT signal harmonic) htime
  simp only [cycleDFT, ZMod.dft_const_smul, map_sub, Pi.smul_apply,
    Pi.sub_apply] at hfreq
  change (modulus : ℂ) • cycleDFT word harmonic =
    (base ^ width : ℂ) • cycleDFT remainder harmonic -
      cycleDFT (fun index => remainder (index + (width : ZMod length))) harmonic at hfreq
  rw [cycle_dft_forward_shift] at hfreq
  have hmod : (modulus : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne modulus)
  apply (mul_left_cancel₀ hmod)
  calc
    (modulus : ℂ) * cycleDFT (slidingWordSignal base width states) harmonic =
        (base ^ width : ℂ) * cycleDFT (remainderSignal states) harmonic -
          ZMod.stdAddChar ((width : ZMod length) * harmonic) *
            cycleDFT (remainderSignal states) harmonic := by
              simpa only [smul_eq_mul] using hfreq
    _ = (modulus : ℂ) *
          ((((base ^ width : ℂ) - ZMod.stdAddChar
            ((width : ZMod length) * harmonic)) / (modulus : ℂ)) *
            cycleDFT (remainderSignal states) harmonic) := by
              field_simp

/-- The character is a point on the complex unit circle. -/
theorem cycle_phase_norm_one (phase : ZMod length) :
    ‖ZMod.stdAddChar phase‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle phase).norm_coe

/-- The character phase is exactly the positive complex exponential printed in the source. -/
theorem cycle_phase_eq_exponential (width : ℕ) (harmonic : ZMod length) :
    ZMod.stdAddChar ((width : ZMod length) * harmonic) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((width * harmonic.val : ℕ) : ℂ) / (length : ℂ)) := by
  have hcast : (width : ZMod length) * harmonic =
      (((width * harmonic.val : ℕ) : ℤ) : ZMod length) := by
    simp
  rw [hcast, ZMod.stdAddChar_coe]
  norm_cast

/-- The printed exponential multiplier, derived from an actual one-digit cycle. -/
theorem sliding_word_source_dft_formula (base width : ℕ)
    (states : ZMod length → Fin modulus)
    (hcycle : IsDigitCycle base states) (harmonic : ZMod length) :
    cycleDFT (slidingWordSignal base width states) harmonic =
      (((base ^ width : ℂ) -
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((width * harmonic.val : ℕ) : ℂ) / (length : ℂ))) / (modulus : ℂ)) *
        cycleDFT (remainderSignal states) harmonic := by
  rw [← cycle_phase_eq_exponential]
  exact sliding_word_dft_multiplier base width states
    (digit_cycle_is_block_cycle base width states hcycle) harmonic

/-- Positive block width and base greater than one prevent a zero Fourier multiplier. -/
theorem sliding_word_multiplier_ne_zero (base width : ℕ)
    (hbase : 1 < base) (hwidth : 0 < width)
    (harmonic : ZMod length) :
    (base ^ width : ℂ) - ZMod.stdAddChar
      ((width : ZMod length) * harmonic) ≠ 0 := by
  have hbig : 1 < base ^ width := Nat.one_lt_pow hwidth.ne' hbase
  intro hzero
  have heq : (base ^ width : ℂ) =
      ZMod.stdAddChar ((width : ZMod length) * harmonic) := sub_eq_zero.mp hzero
  have hnorm : ‖(base ^ width : ℂ)‖ = 1 := by
    rw [heq, cycle_phase_norm_one]
  have hnormR : (base ^ width : ℝ) = 1 := by simpa using hnorm
  have hbigR : (1 : ℝ) < (base ^ width : ℝ) := by exact_mod_cast hbig
  exact (ne_of_gt hbigR) hnormR

/-- A complete periodic sliding-word signal has exactly the state's spectral zeros. -/
theorem sliding_word_dft_zero_iff (base width : ℕ)
    (hbase : 1 < base) (hwidth : 0 < width)
    (states : ZMod length → Fin modulus)
    (hcycle : IsBlockCycle base width states) (harmonic : ZMod length) :
    cycleDFT (slidingWordSignal base width states) harmonic = 0 ↔
      cycleDFT (remainderSignal states) harmonic = 0 := by
  rw [sliding_word_dft_multiplier base width states hcycle harmonic]
  have hq : (modulus : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne modulus)
  have hfactor : ((base ^ width : ℂ) -
      ZMod.stdAddChar ((width : ZMod length) * harmonic)) / (modulus : ℂ) ≠ 0 :=
    div_ne_zero (sliding_word_multiplier_ne_zero base width hbase hwidth harmonic) hq
  simp [hfactor]

/-- Every harmonic multiplier lies in the source's real interval. -/
theorem sliding_word_multiplier_norm_bounds (base width : ℕ)
    (harmonic : ZMod length) :
    ((base ^ width : ℝ) - 1) / (modulus : ℝ) ≤
      ‖((base ^ width : ℂ) -
        ZMod.stdAddChar ((width : ZMod length) * harmonic)) / (modulus : ℂ)‖ ∧
      ‖((base ^ width : ℂ) -
        ZMod.stdAddChar ((width : ZMod length) * harmonic)) / (modulus : ℂ)‖ ≤
        ((base ^ width : ℝ) + 1) / (modulus : ℝ) := by
  let phase := ZMod.stdAddChar ((width : ZMod length) * harmonic)
  have hphase : ‖phase‖ = 1 := cycle_phase_norm_one _
  have hbaseNorm : ‖(base ^ width : ℂ)‖ = (base ^ width : ℝ) := by simp
  have hq : (0 : ℝ) < modulus := by exact_mod_cast (NeZero.pos modulus)
  have hqNorm : ‖(modulus : ℂ)‖ = (modulus : ℝ) := by simp
  have hlower : (base ^ width : ℝ) - 1 ≤ ‖(base ^ width : ℂ) - phase‖ := by
    have h := norm_sub_norm_le (base ^ width : ℂ) phase
    rw [hbaseNorm, hphase] at h
    exact h
  have hupper : ‖(base ^ width : ℂ) - phase‖ ≤
      (base ^ width : ℝ) + 1 := by
    calc
      ‖(base ^ width : ℂ) - phase‖ ≤
          ‖(base ^ width : ℂ)‖ + ‖phase‖ := norm_sub_le _ _
      _ = (base ^ width : ℝ) + 1 := by rw [hbaseNorm, hphase]
  simp only [norm_div, hqNorm]
  exact ⟨div_le_div_of_nonneg_right hlower hq.le,
    div_le_div_of_nonneg_right hupper hq.le⟩

end Continuance.NumberOcean
