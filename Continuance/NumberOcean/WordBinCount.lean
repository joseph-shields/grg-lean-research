import Continuance.NumberOcean.WordRecovery
import Mathlib.Order.Interval.Finset.Nat

/-!
# Full-space word bins

Source: PUB01, the unnumbered equation `eq:bins` and the following balance claim.
The word bins range over every canonical state, not one chosen orbit.
-/

namespace Continuance.NumberOcean

/-- All canonical states producing a specified word. -/
def wordBinStates (modulus base width word : ℕ) : Finset ℕ :=
  (Finset.range modulus).filter
    (fun state => emittedQuotient modulus (base ^ width) state = word)

/-- Word states are an exact half-open integer interval. -/
theorem word_bin_states_eq_interval (modulus base width word : ℕ)
    (hmod : 0 < modulus) (hbase : 0 < base) (hword : word < base ^ width) :
    wordBinStates modulus base width word =
      Finset.Ico ((word * modulus) ⌈/⌉ (base ^ width))
        (((word + 1) * modulus) ⌈/⌉ (base ^ width)) := by
  let multiplier := base ^ width
  have hmul : 0 < multiplier := pow_pos hbase _
  have hupper : ((word + 1) * modulus) ⌈/⌉ multiplier ≤ modulus := by
    apply (ceilDiv_le_iff_le_mul hmul).2
    have hw : word + 1 ≤ multiplier := Nat.succ_le_of_lt hword
    exact Nat.mul_le_mul_right modulus hw
  have hquot (state : ℕ) :
      emittedQuotient modulus multiplier state = word ↔
        word * modulus ≤ multiplier * state ∧
          multiplier * state < (word + 1) * modulus := by
    simp only [emittedQuotient]
    constructor
    · intro h
      constructor
      · exact (Nat.le_div_iff_mul_le hmod).mp (by omega)
      · exact (Nat.div_lt_iff_lt_mul hmod).mp (by omega)
    · rintro ⟨hlo, hhi⟩
      apply Nat.le_antisymm
      · have h := (Nat.div_lt_iff_lt_mul hmod).mpr hhi
        omega
      · exact (Nat.le_div_iff_mul_le hmod).mpr hlo
  ext state
  simp only [wordBinStates, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  rw [hquot]
  constructor
  · rintro ⟨_, hlo, hhi⟩
    constructor
    · exact (ceilDiv_le_iff_le_mul hmul).2 hlo
    · by_contra hn
      have hb := (ceilDiv_le_iff_le_mul hmul).1 (Nat.le_of_not_gt hn)
      omega
  · rintro ⟨hlo, hhi⟩
    have hstate : state < modulus := lt_of_lt_of_le hhi hupper
    constructor
    · exact hstate
    · constructor
      · exact (ceilDiv_le_iff_le_mul hmul).1 hlo
      · apply Nat.lt_of_not_ge
        intro hb
        exact (Nat.not_le.mpr hhi) ((ceilDiv_le_iff_le_mul hmul).2 hb)

/-- The source ceiling-difference formula for every in-range word. -/
theorem word_bin_count_formula (modulus base width word : ℕ)
    (hmod : 0 < modulus) (hbase : 0 < base) (hword : word < base ^ width) :
    (wordBinStates modulus base width word).card =
      (((word + 1) * modulus) ⌈/⌉ (base ^ width)) -
        ((word * modulus) ⌈/⌉ (base ^ width)) := by
  rw [word_bin_states_eq_interval modulus base width word hmod hbase hword]
  exact Nat.card_Ico _ _

private theorem ceilDiv_add_mul (n m k : ℕ) (hm : 0 < m) :
    (n + m * k) ⌈/⌉ m = (n ⌈/⌉ m) + k := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  have hh : n + m * k + m - 1 = (n + m - 1) + m * k := by omega
  rw [hh]
  exact Nat.add_mul_div_left (n + m - 1) k hm

private theorem ceilDiv_small_step (n m r : ℕ) (hm : 0 < m) (hr : r < m) :
    n ⌈/⌉ m ≤ (n + r) ⌈/⌉ m ∧
      (n + r) ⌈/⌉ m ≤ n ⌈/⌉ m + 1 := by
  have hlow : n ≤ m * (n ⌈/⌉ m) :=
    (ceilDiv_le_iff_le_mul hm).1 le_rfl
  have hhigh : n + r ≤ m * ((n + r) ⌈/⌉ m) :=
    (ceilDiv_le_iff_le_mul hm).1 le_rfl
  constructor
  · apply (ceilDiv_le_iff_le_mul hm).2
    omega
  · apply (ceilDiv_le_iff_le_mul hm).2
    nlinarith

private theorem ceilDiv_word_decompose (q m w : ℕ) (hm : 0 < m) :
    (w * q) ⌈/⌉ m = w * (q / m) + (w * (q % m)) ⌈/⌉ m := by
  have heq : w * q = w * (q % m) + m * (w * (q / m)) := by
    conv_lhs => rw [← Nat.mod_add_div q m]
    ring
  rw [heq, ceilDiv_add_mul (w * (q % m)) m (w * (q / m)) hm]
  omega

private theorem word_bin_count_floor_or_ceil_multiplier (q m w : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hw : w < m) :
    ((Finset.range q).filter (fun state => emittedQuotient q m state = w)).card =
      q / m ∨
    ((Finset.range q).filter (fun state => emittedQuotient q m state = w)).card =
      q / m + 1 := by
  have hr : q % m < m := Nat.mod_lt _ hm
  have hstep := ceilDiv_small_step (w * (q % m)) m (q % m) hm hr
  have hd1 := ceilDiv_word_decompose q m w hm
  have hd2 := ceilDiv_word_decompose q m (w + 1) hm
  have hresmul : (w + 1) * (q % m) = w * (q % m) + q % m := by ring
  rw [hresmul] at hd2
  have hmul : (w + 1) * (q / m) = w * (q / m) + q / m := by ring
  have hformula :
      ((Finset.range q).filter (fun state => emittedQuotient q m state = w)).card =
        ((w + 1) * q) ⌈/⌉ m - (w * q) ⌈/⌉ m := by
    simpa [wordBinStates] using (word_bin_count_formula q m 1 w hq hm (by simpa using hw))
  have hqdiv : 0 ≤ q / m := Nat.zero_le _
  omega

/-- Each full-space word bin has the lower or upper average size. -/
theorem word_bin_count_floor_or_ceil (modulus base width word : ℕ)
    (hmod : 0 < modulus) (hbase : 0 < base)
    (hword : word < base ^ width) :
    (wordBinStates modulus base width word).card = modulus / (base ^ width) ∨
      (wordBinStates modulus base width word).card = modulus / (base ^ width) + 1 := by
  simpa [wordBinStates] using
    word_bin_count_floor_or_ceil_multiplier modulus (base ^ width) word
      hmod (pow_pos hbase _) hword

/-- Any two full-space word-bin counts differ by at most one. -/
theorem word_bin_counts_differ_at_most_one (modulus base width first second : ℕ)
    (hmod : 0 < modulus) (hbase : 0 < base)
    (hfirst : first < base ^ width) (hsecond : second < base ^ width) :
    (wordBinStates modulus base width first).card ≤
        (wordBinStates modulus base width second).card + 1 ∧
      (wordBinStates modulus base width second).card ≤
        (wordBinStates modulus base width first).card + 1 := by
  have hf := word_bin_count_floor_or_ceil modulus base width first hmod hbase hfirst
  have hs := word_bin_count_floor_or_ceil modulus base width second hmod hbase hsecond
  omega

end Continuance.NumberOcean
