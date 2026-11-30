import Continuance.NumberOcean.PeriodicDigitInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! PUB01 lines 444–453: formal eventual series, rational words and endpoint. -/

namespace Continuance.NumberOcean

theorem finite_orbit_eventually_periodic {α : Type*} [Finite α]
    (f : α → α) (start : α) :
    ∃ transient period : ℕ, 0 < period ∧
      ∀ n : ℕ, (f^[transient + n + period]) start = (f^[transient + n]) start := by
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (f^[k]) start)
  have hexists : ∃ a b : ℕ, a < b ∧ (f^[a]) start = (f^[b]) start := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨m,n,hlt,heq⟩
    · exact ⟨n,m,hgt,heq.symm⟩
  obtain ⟨a,b,hab,habEq⟩ := hexists
  refine ⟨a,b-a,by omega,?_⟩
  intro k
  have hrepeat : (f^[k]) ((f^[b]) start) = (f^[k]) ((f^[a]) start) := congrArg (f^[k]) habEq.symm
  simp only [← Function.iterate_add_apply] at hrepeat
  convert hrepeat using 1 <;> congr 1 <;> omega

theorem one_digit_iterate_eq_word (modulus base width : ℕ)
    (state : Fin modulus) :
    ((wordSuccessor modulus base 1)^[width]) state =
      wordSuccessor modulus base width state := by
  induction width with
  | zero =>
      apply Fin.ext
      simp [wordSuccessor, successor, Nat.mod_eq_of_lt state.isLt]
  | succ width ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Fin.ext
      change successor modulus (base ^ 1)
          (successor modulus (base ^ width) state.val) =
        successor modulus (base ^ (width + 1)) state.val
      rw [pow_one, successor_composition]
      simp only [pow_succ]
      rw [Nat.mul_comm base (base ^ width)]

theorem canonical_remainder_eventually_periodic (modulus base : ℕ)
    (start : Fin modulus) :
    ∃ transient period : ℕ, 0 < period ∧
      ∀ n : ℕ,
        ((wordSuccessor modulus base 1)^[transient + n + period]) start =
          ((wordSuccessor modulus base 1)^[transient + n]) start := by
  exact finite_orbit_eventually_periodic (wordSuccessor modulus base 1) start

theorem canonical_digits_eventually_periodic (modulus base : ℕ)
    (start : Fin modulus) :
    ∃ transient period : ℕ, 0 < period ∧
      ∀ n : ℕ,
        wordValue modulus base 1
          (((wordSuccessor modulus base 1)^[transient + n + period]) start) =
        wordValue modulus base 1
          (((wordSuccessor modulus base 1)^[transient + n]) start) := by
  obtain ⟨transient, period, hperiod, hstates⟩ :=
    canonical_remainder_eventually_periodic modulus base start
  exact ⟨transient, period, hperiod, fun n => congrArg (wordValue modulus base 1) (hstates n)⟩

variable {length modulus : ℕ} [NeZero length]

theorem periodic_word_fraction (base : ℕ) (hbase : 1 < base)
    (states : ZMod length → Fin modulus) (hcycle : IsDigitCycle base states)
    (index : ZMod length) :
    (wordValue modulus base length (states index) : ℚ) /
      ((base : ℚ) ^ length - 1) = ((states index).val : ℚ) / (modulus : ℚ) := by
  have hblock := digit_cycle_is_block_cycle base length states hcycle index
  have hnat := word_balance modulus base length (states index)
  rw [← hblock] at hnat
  have hperiod : index + (length : ZMod length) = index := by simp
  rw [hperiod] at hnat
  have hq : (modulus : ℚ) * (wordValue modulus base length (states index) : ℚ) +
      ((states index).val : ℚ) =
        (base : ℚ) ^ length * ((states index).val : ℚ) := by
    exact_mod_cast hnat
  have hpow : 1 < base ^ length := one_lt_pow' hbase (NeZero.ne length)
  have hpowq : (1 : ℚ) < (base : ℚ) ^ length := by exact_mod_cast hpow
  have hden : (base : ℚ) ^ length - 1 ≠ 0 := by linarith
  have hmod : (modulus : ℚ) ≠ 0 := by
    have hm : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) (states index).isLt
    exact_mod_cast hm.ne'
  field_simp
  nlinarith [hq]

theorem periodic_word_not_maximal (base : ℕ) (hbase : 1 < base)
    (states : ZMod length → Fin modulus) (hcycle : IsDigitCycle base states)
    (index : ZMod length) :
    wordValue modulus base length (states index) < base ^ length - 1 := by
  have hblock := digit_cycle_is_block_cycle base length states hcycle index
  have hnat := word_balance modulus base length (states index)
  rw [← hblock] at hnat
  have hperiod : index + (length : ZMod length) = index := by simp
  rw [hperiod] at hnat
  have hpow : 1 < base ^ length := one_lt_pow' hbase (NeZero.ne length)
  have hmod := (states index).isLt
  have hpowSub : base ^ length - 1 + 1 = base ^ length := by omega
  by_contra hn
  have hlarge : base ^ length - 1 ≤ wordValue modulus base length (states index) := by omega
  nlinarith [Nat.mul_le_mul_left modulus hlarge, Nat.mul_le_mul_right (base ^ length - 1) (Nat.succ_le_of_lt hmod)]

theorem maximal_word_fraction_is_one (base width : ℕ) (hbase : 1 < base)
    (hwidth : 0 < width) :
    ((base ^ width - 1 : ℕ) : ℚ) / ((base : ℚ) ^ width - 1) = 1 := by
  have hpow : 1 < base ^ width := one_lt_pow' hbase (by omega)
  have hpowq : (1 : ℚ) < (base : ℚ) ^ width := by exact_mod_cast hpow
  have hcast : (((base ^ width - 1 : ℕ) : ℚ)) = (base : ℚ) ^ width - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_cast
  rw [hcast]
  exact div_self (by linarith)


open PowerSeries

noncomputable def transientSeries (transient : ℕ) (digits : ℕ → ℚ) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range transient, C (digits (j + 1)) * X ^ (j + 1)

noncomputable def cycleSeries (period : ℕ) (digits : ℕ → ℚ) : ℚ⟦X⟧ :=
  ∑ j ∈ Finset.range period, C (digits (j + 1)) * X ^ (j + 1)

noncomputable def repeatedBlockPrefix (transient period repeats : ℕ)
    (before cycle : ℕ → ℚ) : ℚ⟦X⟧ :=
  transientSeries transient before + X ^ transient * cycleSeries period cycle *
    ∑ block ∈ Finset.range repeats, (X ^ period) ^ block

theorem repeated_block_geometric (transient period repeats : ℕ)
    (before cycle : ℕ → ℚ) :
    (1 - (X : ℚ⟦X⟧) ^ period) *
      (repeatedBlockPrefix transient period repeats before cycle - transientSeries transient before) =
      X ^ transient * cycleSeries period cycle * (1 - X ^ (period * repeats)) := by
  unfold repeatedBlockPrefix
  have hgeom := geom_sum_mul_neg ((X : ℚ⟦X⟧) ^ period) repeats
  rw [← pow_mul] at hgeom
  calc
    (1 - (X : ℚ⟦X⟧) ^ period) *
      (transientSeries transient before + X ^ transient * cycleSeries period cycle *
          ∑ block ∈ Finset.range repeats, (X ^ period) ^ block - transientSeries transient before) =
        X ^ transient * cycleSeries period cycle *
          ((∑ block ∈ Finset.range repeats, (X ^ period) ^ block) * (1 - X ^ period)) := by ring
    _ = X ^ transient * cycleSeries period cycle * (1 - X ^ (period * repeats)) := by rw [hgeom]


noncomputable def eventualFormalSeries (transient period : ℕ)
    (before cycle : ℕ → ℚ) : ℚ⟦X⟧ :=
  transientSeries transient before + X ^ transient * cycleSeries period cycle *
    (1 - X ^ period)⁻¹

theorem eventual_formal_series_identity (transient period : ℕ) (hperiod : 0 < period)
    (before cycle : ℕ → ℚ) :
    (1 - (X : ℚ⟦X⟧) ^ period) *
      (eventualFormalSeries transient period before cycle - transientSeries transient before) =
        X ^ transient * cycleSeries period cycle := by
  have hconst : PowerSeries.constantCoeff (1 - (X : ℚ⟦X⟧) ^ period) ≠ 0 := by
    simp [map_sub, map_pow, PowerSeries.constantCoeff_X, hperiod.ne' ]
  unfold eventualFormalSeries
  calc
    (1 - (X : ℚ⟦X⟧) ^ period) *
      (transientSeries transient before + X ^ transient * cycleSeries period cycle *
          (1 - X ^ period)⁻¹ - transientSeries transient before) =
        X ^ transient * cycleSeries period cycle *
          ((1 - X ^ period) * (1 - X ^ period)⁻¹) := by ring
    _ = X ^ transient * cycleSeries period cycle := by
      rw [PowerSeries.mul_inv_cancel _ hconst]
      ring


theorem eventual_formal_series_unique (transient period : ℕ) (hperiod : 0 < period)
    (before cycle : ℕ → ℚ) (G : ℚ⟦X⟧)
    (hG : (1 - X ^ period) * (G - transientSeries transient before) =
      X ^ transient * cycleSeries period cycle) :
    G = eventualFormalSeries transient period before cycle := by
  have hconst : PowerSeries.constantCoeff (1 - (X : ℚ⟦X⟧) ^ period) ≠ 0 := by
    simp [map_sub, map_pow, PowerSeries.constantCoeff_X, hperiod.ne']
  have hunit : IsUnit (1 - (X : ℚ⟦X⟧) ^ period) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hconst)
  have heq : (1 - X ^ period) * (G - transientSeries transient before) =
      (1 - X ^ period) *
        (eventualFormalSeries transient period before cycle - transientSeries transient before) := by
    rw [hG, eventual_formal_series_identity transient period hperiod before cycle]
  have hcancel := hunit.mul_left_cancel heq
  linear_combination hcancel


/-- Actual finite transient and periodic quotient words evaluate to the input fraction. -/
theorem eventual_word_fraction (modulus base transient period : ℕ)
    (hbase : 1 < base) (hperiodPos : 0 < period)
    (start : Fin modulus)
    (hcycle : wordSuccessor modulus base period
      (wordSuccessor modulus base transient start) =
        wordSuccessor modulus base transient start) :
    ((start.val : ℚ) / modulus) =
      (wordValue modulus base transient start : ℚ) / (base : ℚ) ^ transient +
        (wordValue modulus base period (wordSuccessor modulus base transient start) : ℚ) /
          ((base : ℚ) ^ transient * ((base : ℚ) ^ period - 1)) := by
  let tail := wordSuccessor modulus base transient start
  have htNat := word_balance modulus base transient start
  have hcNat := word_balance modulus base period tail
  change wordSuccessor modulus base period tail = tail at hcycle
  rw [hcycle] at hcNat
  have ht : (modulus : ℚ) * (wordValue modulus base transient start : ℚ) +
      (tail.val : ℚ) = (base : ℚ) ^ transient * (start.val : ℚ) := by
    exact_mod_cast htNat
  have hc : (modulus : ℚ) * (wordValue modulus base period tail : ℚ) +
      (tail.val : ℚ) = (base : ℚ) ^ period * (tail.val : ℚ) := by
    exact_mod_cast hcNat
  have hq : (modulus : ℚ) ≠ 0 := by
    have h : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) start.isLt
    exact_mod_cast h.ne'
  have hb : (base : ℚ) ≠ 0 := by exact_mod_cast (by omega : base ≠ 0)
  have hpow : 1 < base ^ period := one_lt_pow' hbase (by omega)
  have hpowq : (1 : ℚ) < (base : ℚ) ^ period := by exact_mod_cast hpow
  have hden : (base : ℚ) ^ period - 1 ≠ 0 := by linarith
  field_simp
  nlinarith [ht,hc]


/-- Every canonical input has finite transient/repeating words with this exact fraction. -/
theorem canonical_eventual_word_fraction (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) :
    ∃ transient period : ℕ, 0 < period ∧
      (start.val : ℚ) / modulus =
        (wordValue modulus base transient start : ℚ) / (base : ℚ) ^ transient +
          (wordValue modulus base period
            (wordSuccessor modulus base transient start) : ℚ) /
            ((base : ℚ) ^ transient * ((base : ℚ) ^ period - 1)) := by
  obtain ⟨transient, period, hperiod, hrepeat⟩ :=
    canonical_remainder_eventually_periodic modulus base start
  have hcycle : wordSuccessor modulus base period
      (wordSuccessor modulus base transient start) =
        wordSuccessor modulus base transient start := by
    rw [← one_digit_iterate_eq_word modulus base period,
      ← one_digit_iterate_eq_word modulus base transient]
    have hEq : ((wordSuccessor modulus base 1)^[period + transient]) start =
        ((wordSuccessor modulus base 1)^[transient]) start := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hrepeat 0
    simpa only [Function.iterate_add_apply] using hEq
  exact ⟨transient, period, hperiod,
    eventual_word_fraction modulus base transient period hbase hperiod start hcycle⟩


def trajectoryDigit (modulus base : ℕ) (start : Fin modulus) (index : ℕ) : ℕ :=
  wordValue modulus base 1 (((wordSuccessor modulus base 1)^[index]) start)

def trajectoryDigitWord (modulus base count : ℕ) (start : Fin modulus) : ℕ :=
  ∑ j ∈ Finset.range count,
    base ^ (count - 1 - j) * trajectoryDigit modulus base start j

theorem trajectory_digit_word_succ (modulus base count : ℕ) (start : Fin modulus) :
    trajectoryDigitWord modulus base (count + 1) start =
      base * trajectoryDigitWord modulus base count start +
        trajectoryDigit modulus base start count := by
  simp only [trajectoryDigitWord, Finset.sum_range_succ]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have heq : count + 1 - 1 - j = (count - 1 - j) + 1 := by omega
    rw [heq, pow_succ]
    ring
  · simp

theorem trajectory_digit_word_eq_quotient (modulus base count : ℕ)
    (start : Fin modulus) :
    trajectoryDigitWord modulus base count start = wordValue modulus base count start := by
  induction count with
  | zero => simp [trajectoryDigitWord, wordValue, emittedQuotient,
        Nat.div_eq_of_lt start.isLt]
  | succ count ih =>
      rw [trajectory_digit_word_succ, ih]
      have hconcat := word_concatenation modulus base count 1 start
      rw [← one_digit_iterate_eq_word modulus base count] at hconcat
      simpa [trajectoryDigit, pow_one] using hconcat.symm


theorem trajectory_digit_sum_at_inverse_base (modulus base count : ℕ)
    (hbase : 1 < base) (start : Fin modulus) :
    (∑ j ∈ Finset.range count,
      (trajectoryDigit modulus base start j : ℚ) / (base : ℚ) ^ (j + 1)) =
      (wordValue modulus base count start : ℚ) / (base : ℚ) ^ count := by
  have hb : (base : ℚ) ≠ 0 := by exact_mod_cast (by omega : base ≠ 0)
  calc
    (∑ j ∈ Finset.range count,
      (trajectoryDigit modulus base start j : ℚ) / (base : ℚ) ^ (j + 1)) =
      ∑ j ∈ Finset.range count,
        ((base : ℚ) ^ (count - 1 - j) * trajectoryDigit modulus base start j) /
          (base : ℚ) ^ count := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjlt := Finset.mem_range.mp hj
            have heq : count = (count - 1 - j) + (j + 1) := by omega
            have hpow : (base : ℚ) ^ count =
                (base : ℚ) ^ (count - 1 - j) * (base : ℚ) ^ (j + 1) := by
              conv_lhs => rw [heq, pow_add]
            rw [hpow]
            field_simp
    _ = (trajectoryDigitWord modulus base count start : ℚ) / (base : ℚ) ^ count := by
          rw [← Finset.sum_div]
          simp only [trajectoryDigitWord, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    _ = (wordValue modulus base count start : ℚ) / (base : ℚ) ^ count := by
          rw [trajectory_digit_word_eq_quotient]


/-- Evaluation of the printed transient-plus-cycle generating expression at 1/base. -/
theorem canonical_series_at_inverse_base (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) :
    ∃ transient period : ℕ, 0 < period ∧
      (start.val : ℚ) / modulus =
        (∑ j ∈ Finset.range transient,
          (trajectoryDigit modulus base start j : ℚ) / (base : ℚ) ^ (j + 1)) +
        (1 / (base : ℚ) ^ transient) *
          ((∑ j ∈ Finset.range period,
            (trajectoryDigit modulus base
              (wordSuccessor modulus base transient start) j : ℚ) /
                (base : ℚ) ^ (j + 1)) /
            (1 - 1 / (base : ℚ) ^ period)) := by
  obtain ⟨transient, period, hperiod, hfrac⟩ :=
    canonical_eventual_word_fraction modulus base hbase start
  refine ⟨transient, period, hperiod, ?_⟩
  rw [trajectory_digit_sum_at_inverse_base modulus base transient hbase start,
    trajectory_digit_sum_at_inverse_base modulus base period hbase
      (wordSuccessor modulus base transient start)]
  have hb : (base : ℚ) ≠ 0 := by exact_mod_cast (by omega : base ≠ 0)
  have hpow : 1 < base ^ period := one_lt_pow' hbase (by omega)
  have hpowq : (1 : ℚ) < (base : ℚ) ^ period := by exact_mod_cast hpow
  have hpowne : (base : ℚ) ^ period - 1 ≠ 0 := by linarith
  have hbasepow : (base : ℚ) ^ period ≠ 0 := pow_ne_zero _ hb
  have hden : 1 - 1 / (base : ℚ) ^ period ≠ 0 := by
    have heq : 1 - 1 / (base : ℚ) ^ period =
        ((base : ℚ) ^ period - 1) / (base : ℚ) ^ period := by
      field_simp
    rw [heq]
    exact div_ne_zero hpowne hbasepow
  rw [hfrac]
  field_simp

end Continuance.NumberOcean
