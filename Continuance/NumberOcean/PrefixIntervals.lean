import Continuance.NumberOcean.EventuallyPeriodicSeries
import Continuance.NumberOcean.DivisionClauses
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace Continuance.NumberOcean

def infinitePrefixWord (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) : ℕ :=
  Nat.ofDigits base (((List.range width).map fun index => (digits index).val).reverse)

theorem infinitePrefixWord_succ (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) :
    infinitePrefixWord base digits (width + 1) =
      base * infinitePrefixWord base digits width + (digits width).val := by
  simp only [infinitePrefixWord, List.range_succ, List.map_append, List.map_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append,
    Nat.ofDigits_cons]
  omega

theorem infinitePrefixWord_lt_pow (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    infinitePrefixWord base digits width < base ^ width := by
  have h : Nat.ofDigits base (((List.range width).map fun index => (digits index).val).reverse)
      < base ^ (((List.range width).map fun index => (digits index).val).reverse.length) := by
    apply Nat.ofDigits_lt_base_pow_length hbase
    intro d hd
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact (digits index).isLt
  simpa [infinitePrefixWord] using h

noncomputable def prefixLower (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) : ℝ :=
  (infinitePrefixWord base digits width : ℝ) / (base : ℝ) ^ width

noncomputable def prefixUpper (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) : ℝ :=
  ((infinitePrefixWord base digits width + 1 : ℕ) : ℝ) / (base : ℝ) ^ width

theorem prefix_bounds (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    0 ≤ prefixLower base digits width ∧
    prefixLower base digits width < prefixUpper base digits width ∧
    prefixUpper base digits width ≤ 1 := by
  have hp : 0 < (base : ℝ) ^ width := by positivity
  have hw := infinitePrefixWord_lt_pow base hbase digits width
  unfold prefixLower prefixUpper
  constructor
  · positivity
  constructor
  · exact (div_lt_div_iff₀ hp hp).2 (by push_cast; nlinarith)
  · exact (div_le_one hp).2 (by exact_mod_cast hw)

theorem prefix_lower_mono (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixLower base digits width ≤ prefixLower base digits (width + 1) := by
  have hp : 0 < (base : ℝ) ^ width := by positivity
  have hb : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hd : (digits width).val < base := (digits width).isLt
  rw [prefixLower, prefixLower, infinitePrefixWord_succ, pow_succ]
  push_cast
  apply (div_le_div_iff₀ hp (mul_pos hp hb)).2
  nlinarith

theorem prefix_upper_antitone (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixUpper base digits (width + 1) ≤ prefixUpper base digits width := by
  have hp : 0 < (base : ℝ) ^ width := by positivity
  have hb : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hd : ((digits width).val : ℝ) + 1 ≤ (base : ℝ) := by
    exact_mod_cast (by omega : (digits width).val + 1 ≤ base)
  rw [prefixUpper, prefixUpper, infinitePrefixWord_succ, pow_succ]
  push_cast
  apply (div_le_div_iff₀ (mul_pos hp hb) hp).2
  nlinarith

theorem prefix_interval_width (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixUpper base digits width - prefixLower base digits width =
      (1 / (base : ℝ)) ^ width := by
  have hp : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  unfold prefixUpper prefixLower
  push_cast
  rw [← sub_div, add_sub_cancel_left]
  simp [one_div, inv_pow]

def prefixClosed (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) : Set ℝ :=
  Set.Icc (prefixLower base digits width) (prefixUpper base digits width)

theorem prefixClosed_nested (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixClosed base digits (width + 1) ⊆ prefixClosed base digits width := by
  intro x hx
  change x ∈ Set.Icc _ _ at hx ⊢
  exact ⟨(prefix_lower_mono base hbase digits width).trans hx.1,
    hx.2.trans (prefix_upper_antitone base hbase digits width)⟩

theorem prefix_interval_width_tendsto_zero (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) :
    Filter.Tendsto (fun width : ℕ =>
      prefixUpper base digits width - prefixLower base digits width)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hb : (0 : ℝ) ≤ 1 / (base : ℝ) := by positivity
  have hlt : 1 / (base : ℝ) < 1 := by
    apply (div_lt_one (by exact_mod_cast (by omega : 0 < base))).2
    exact_mod_cast hbase
  simpa only [prefix_interval_width base hbase digits] using
    tendsto_pow_atTop_nhds_zero_of_lt_one hb hlt

theorem prefixClosed_unique (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) {x y : ℝ}
    (hx : ∀ width, x ∈ prefixClosed base digits width)
    (hy : ∀ width, y ∈ prefixClosed base digits width) : x = y := by
  have hlim := prefix_interval_width_tendsto_zero base hbase digits
  have hxy : x - y ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun width => by
      have h₁ := (hx width : x ∈ Set.Icc _ _)
      have h₂ := (hy width : y ∈ Set.Icc _ _)
      change _ ≤ _ ∧ _ ≤ _ at h₁ h₂
      linarith)
  have hyx : y - x ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun width => by
      have h₁ := hx width
      have h₂ := hy width
      change _ ≤ _ ∧ _ ≤ _ at h₁ h₂
      linarith)
  linarith

theorem prefixClosed_exists_unique (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) :
    ∃! x : ℝ, ∀ width, x ∈ prefixClosed base digits width := by
  have hne : ∀ width, (prefixClosed base digits width).Nonempty := by
    intro width
    exact ⟨prefixLower base digits width, le_refl _,
      (prefix_bounds base hbase digits width).2.1.le⟩
  have hcompact : IsCompact (prefixClosed base digits 0) := isCompact_Icc
  have hclosed : ∀ width, IsClosed (prefixClosed base digits width) := by
    intro width
    exact isClosed_Icc
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (prefixClosed base digits) (prefixClosed_nested base hbase digits) hne hcompact hclosed
  refine ⟨x, ?_, ?_⟩
  · simpa only [Set.mem_iInter] using hx
  · intro y hy
    exact prefixClosed_unique base hbase digits hy (by simpa only [Set.mem_iInter] using hx)


def zeroTailDigits (base : ℕ) (hbase : 1 < base) (first : Fin base) : ℕ → Fin base
  | 0 => first
  | _ + 1 => ⟨0, by omega⟩

def maximalTailDigits (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (hfirst : 0 < first.val) : ℕ → Fin base
  | 0 => ⟨first.val - 1, by omega⟩
  | _ + 1 => ⟨base - 1, by omega⟩

theorem zeroTail_prefix_succ (base : ℕ) (hbase : 1 < base) (first : Fin base) (width : ℕ) :
    infinitePrefixWord base (zeroTailDigits base hbase first) (width + 1) =
      first.val * base ^ width := by
  induction width with
  | zero => simp [infinitePrefixWord, zeroTailDigits]
  | succ width ih =>
      rw [infinitePrefixWord_succ]
      simp [zeroTailDigits, ih, pow_succ]
      ring

theorem maximalTail_prefix_succ (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (hfirst : 0 < first.val) (width : ℕ) :
    infinitePrefixWord base (maximalTailDigits base hbase first hfirst) (width + 1) + 1 =
      first.val * base ^ width := by
  induction width with
  | zero => simp [infinitePrefixWord, maximalTailDigits]; omega
  | succ width ih =>
      rw [infinitePrefixWord_succ]
      simp only [maximalTailDigits, Fin.val_mk, pow_succ]
      calc
        base * infinitePrefixWord base (maximalTailDigits base hbase first hfirst) (width + 1) +
            (base - 1) + 1 =
          base * (infinitePrefixWord base (maximalTailDigits base hbase first hfirst) (width + 1) + 1) := by
            rw [mul_add]
            omega
        _ = base * (first.val * base ^ width) := congrArg (fun n : ℕ => base * n) ih
        _ = first.val * (base ^ width * base) := by ring

noncomputable def infinitePathValue (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) : ℝ :=
  Classical.choose (prefixClosed_exists_unique base hbase digits)

theorem infinitePathValue_mem (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    infinitePathValue base hbase digits ∈ prefixClosed base digits width := by
  exact (Classical.choose_spec (prefixClosed_exists_unique base hbase digits)).1 width

theorem zeroTail_value (base : ℕ) (hbase : 1 < base) (first : Fin base) :
    infinitePathValue base hbase (zeroTailDigits base hbase first) =
      (first.val : ℝ) / (base : ℝ) := by
  apply prefixClosed_unique base hbase (zeroTailDigits base hbase first)
    (fun width => infinitePathValue_mem base hbase _ width)
  intro width
  cases width with
  | zero =>
      have hfirst : (first.val : ℝ) ≤ (base : ℝ) := by exact_mod_cast first.isLt.le
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      simp [prefixClosed, prefixLower, prefixUpper, infinitePrefixWord]
      constructor <;> [positivity; exact (div_le_one hb).2 hfirst]
  | succ width =>
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
      have hl : prefixLower base (zeroTailDigits base hbase first) (width + 1) =
          (first.val : ℝ) / (base : ℝ) := by
        rw [prefixLower, zeroTail_prefix_succ, pow_succ]
        push_cast
        field_simp
      change _ ≤ _ ∧ _ ≤ _
      rw [← hl]
      exact ⟨le_refl _, (prefix_bounds base hbase _ (width + 1)).2.1.le⟩

theorem maximalTail_value (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (hfirst : 0 < first.val) :
    infinitePathValue base hbase (maximalTailDigits base hbase first hfirst) =
      (first.val : ℝ) / (base : ℝ) := by
  apply prefixClosed_unique base hbase (maximalTailDigits base hbase first hfirst)
    (fun width => infinitePathValue_mem base hbase _ width)
  intro width
  cases width with
  | zero =>
      have hfirst : (first.val : ℝ) ≤ (base : ℝ) := by exact_mod_cast first.isLt.le
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      simp [prefixClosed, prefixLower, prefixUpper, infinitePrefixWord]
      constructor <;> [positivity; exact (div_le_one hb).2 hfirst]
  | succ width =>
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
      have hu : prefixUpper base (maximalTailDigits base hbase first hfirst) (width + 1) =
          (first.val : ℝ) / (base : ℝ) := by
        rw [prefixUpper, maximalTail_prefix_succ, pow_succ]
        push_cast
        field_simp
      change _ ≤ _ ∧ _ ≤ _
      rw [← hu]
      exact ⟨(prefix_bounds base hbase _ (width + 1)).2.1.le, le_refl _⟩

theorem endpoint_dual_expansions (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (hfirst : 0 < first.val) :
    infinitePathValue base hbase (zeroTailDigits base hbase first) =
      infinitePathValue base hbase (maximalTailDigits base hbase first hfirst) := by
  rw [zeroTail_value, maximalTail_value]

def prefixHalfOpen (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) : Set ℝ :=
  Set.Ico (prefixLower base digits width) (prefixUpper base digits width)

theorem zeroTail_in_halfOpen (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (width : ℕ) :
    infinitePathValue base hbase (zeroTailDigits base hbase first) ∈
      prefixHalfOpen base (zeroTailDigits base hbase first) width := by
  rw [zeroTail_value]
  cases width with
  | zero =>
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      have hd : (first.val : ℝ) < (base : ℝ) := by exact_mod_cast first.isLt
      simp [prefixHalfOpen, prefixLower, prefixUpper, infinitePrefixWord]
      exact ⟨by positivity, (div_lt_one hb).2 hd⟩
  | succ width =>
      have hl : prefixLower base (zeroTailDigits base hbase first) (width + 1) =
          (first.val : ℝ) / (base : ℝ) := by
        rw [prefixLower, zeroTail_prefix_succ, pow_succ]
        have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
        have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
        push_cast
        field_simp
      change _ ≤ _ ∧ _ < _
      rw [← hl]
      exact ⟨le_refl _, (prefix_bounds base hbase _ (width + 1)).2.1⟩

theorem maximalTail_not_halfOpen_one (base : ℕ) (hbase : 1 < base)
    (first : Fin base) (hfirst : 0 < first.val) :
    infinitePathValue base hbase (maximalTailDigits base hbase first hfirst) ∉
      prefixHalfOpen base (maximalTailDigits base hbase first hfirst) 1 := by
  rw [maximalTail_value]
  have hu : prefixUpper base (maximalTailDigits base hbase first hfirst) 1 =
      (first.val : ℝ) / (base : ℝ) := by
    rw [prefixUpper, maximalTail_prefix_succ base hbase first hfirst 0]
    simp
  intro h
  change _ ≤ _ ∧ _ < _ at h
  rw [hu] at h
  exact (lt_irrefl _ h.2)


def shiftDigits (base : ℕ) (digits : ℕ → Fin base) : ℕ → Fin base :=
  fun n => digits (n + 1)

theorem infinitePrefixWord_shift (base : ℕ) (digits : ℕ → Fin base) (width : ℕ) :
    infinitePrefixWord base digits (width + 1) =
      (digits 0).val * base ^ width +
        infinitePrefixWord base (shiftDigits base digits) width := by
  induction width with
  | zero => simp [infinitePrefixWord, shiftDigits]
  | succ width ih =>
      rw [infinitePrefixWord_succ, ih, infinitePrefixWord_succ]
      simp only [shiftDigits, pow_succ]
      ring

theorem prefixLower_shift (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixLower base digits (width + 1) =
      ((digits 0).val + prefixLower base (shiftDigits base digits) width) / (base : ℝ) := by
  rw [prefixLower, infinitePrefixWord_shift, prefixLower, pow_succ]
  push_cast
  have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
  have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
  field_simp

theorem prefixUpper_shift (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    prefixUpper base digits (width + 1) =
      ((digits 0).val + prefixUpper base (shiftDigits base digits) width) / (base : ℝ) := by
  rw [prefixUpper, infinitePrefixWord_shift, prefixUpper, pow_succ]
  push_cast
  have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
  have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
  field_simp
  ring

theorem infinitePathValue_shift (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) :
    infinitePathValue base hbase digits =
      ((digits 0).val + infinitePathValue base hbase (shiftDigits base digits)) / (base : ℝ) := by
  apply prefixClosed_unique base hbase digits
    (fun width => infinitePathValue_mem base hbase digits width)
  intro width
  have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
  cases width with
  | zero =>
      have ht := infinitePathValue_mem base hbase (shiftDigits base digits) 0
      have hd : ((digits 0).val : ℝ) + 1 ≤ (base : ℝ) := by
        exact_mod_cast (by omega : (digits 0).val + 1 ≤ base)
      simp [prefixClosed, prefixLower, prefixUpper, infinitePrefixWord] at ht ⊢
      constructor
      · exact div_nonneg (by linarith [ht.1]) hb.le
      · apply (div_le_one hb).2
        linarith [ht.2]
  | succ width =>
      have ht := infinitePathValue_mem base hbase (shiftDigits base digits) width
      change _ ≤ _ ∧ _ ≤ _ at ht ⊢
      rw [prefixLower_shift base hbase digits width,
        prefixUpper_shift base hbase digits width]
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [ht.1]) hb.le
      · exact div_le_div_of_nonneg_right (by linarith [ht.2]) hb.le

def prependDigits {base : ℕ} : List (Fin base) → (ℕ → Fin base) → (ℕ → Fin base)
  | [], tail => tail
  | first :: rest, tail =>
      fun n => match n with
        | 0 => first
        | m + 1 => prependDigits rest tail m

theorem prepend_value_eq (base : ℕ) (hbase : 1 < base)
    (head : List (Fin base)) (left right : ℕ → Fin base)
    (hvalue : infinitePathValue base hbase left = infinitePathValue base hbase right) :
    infinitePathValue base hbase (prependDigits head left) =
      infinitePathValue base hbase (prependDigits head right) := by
  induction head with
  | nil => exact hvalue
  | cons first rest ih =>
      have hl := infinitePathValue_shift base hbase (prependDigits (first :: rest) left)
      have hr := infinitePathValue_shift base hbase (prependDigits (first :: rest) right)
      change infinitePathValue base hbase (prependDigits (first :: rest) left) =
        ((first.val : ℝ) + infinitePathValue base hbase (prependDigits rest left)) / base at hl
      change infinitePathValue base hbase (prependDigits (first :: rest) right) =
        ((first.val : ℝ) + infinitePathValue base hbase (prependDigits rest right)) / base at hr
      calc
        _ = ((first.val : ℝ) + infinitePathValue base hbase (prependDigits rest left)) / base := hl
        _ = ((first.val : ℝ) + infinitePathValue base hbase (prependDigits rest right)) / base := by rw [ih]
        _ = _ := hr.symm

theorem endpoint_dual_after_prefix (base : ℕ) (hbase : 1 < base)
    (head : List (Fin base)) (first : Fin base) (hfirst : 0 < first.val) :
    infinitePathValue base hbase
        (prependDigits head (zeroTailDigits base hbase first)) =
      infinitePathValue base hbase
        (prependDigits head (maximalTailDigits base hbase first hfirst)) := by
  exact prepend_value_eq base hbase head _ _ (endpoint_dual_expansions base hbase first hfirst)

theorem halfOpen_of_shift (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base)
    (htail : ∀ width,
      infinitePathValue base hbase (shiftDigits base digits) ∈
        prefixHalfOpen base (shiftDigits base digits) width) :
    ∀ width, infinitePathValue base hbase digits ∈ prefixHalfOpen base digits width := by
  intro width
  rw [infinitePathValue_shift]
  have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
  cases width with
  | zero =>
      have ht := htail 0
      have hd : ((digits 0).val : ℝ) + 1 ≤ (base : ℝ) := by
        exact_mod_cast (by omega : (digits 0).val + 1 ≤ base)
      simp [prefixHalfOpen, prefixLower, prefixUpper, infinitePrefixWord] at ht ⊢
      constructor
      · exact div_nonneg (by linarith [ht.1]) hb.le
      · apply (div_lt_one hb).2
        linarith [ht.2]
  | succ width =>
      have ht := htail width
      change _ ≤ _ ∧ _ < _ at ht ⊢
      rw [prefixLower_shift base hbase digits width,
        prefixUpper_shift base hbase digits width]
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [ht.1]) hb.le
      · exact div_lt_div_of_pos_right (by linarith [ht.2]) hb

theorem prepend_zeroTail_greedy (base : ℕ) (hbase : 1 < base)
    (head : List (Fin base)) (first : Fin base) :
    ∀ width,
      infinitePathValue base hbase
        (prependDigits head (zeroTailDigits base hbase first)) ∈
      prefixHalfOpen base (prependDigits head (zeroTailDigits base hbase first)) width := by
  induction head with
  | nil => exact zeroTail_in_halfOpen base hbase first
  | cons digit rest ih =>
      apply halfOpen_of_shift base hbase
      have hshift : shiftDigits base
          (prependDigits (digit :: rest) (zeroTailDigits base hbase first)) =
          prependDigits rest (zeroTailDigits base hbase first) := by
        funext n
        rfl
      simpa only [hshift] using ih

theorem halfOpen_shift_of_mem (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ)
    (hmem : infinitePathValue base hbase digits ∈ prefixHalfOpen base digits (width + 1)) :
    infinitePathValue base hbase (shiftDigits base digits) ∈
      prefixHalfOpen base (shiftDigits base digits) width := by
  have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
  change _ ≤ _ ∧ _ < _ at hmem ⊢
  rw [infinitePathValue_shift, prefixLower_shift base hbase digits width,
    prefixUpper_shift base hbase digits width] at hmem
  constructor
  · by_contra hn
    have hlt : infinitePathValue base hbase (shiftDigits base digits) <
        prefixLower base (shiftDigits base digits) width := lt_of_not_ge hn
    have hdiv := div_lt_div_of_pos_right
      (add_lt_add_left hlt ((digits 0).val : ℝ)) hb
    exact (not_lt_of_ge hmem.1) (by simpa only [add_comm] using hdiv)
  · by_contra hn
    have hge : prefixUpper base (shiftDigits base digits) width ≤
        infinitePathValue base hbase (shiftDigits base digits) := le_of_not_gt hn
    have hdiv := div_le_div_of_nonneg_right
      (add_le_add_left hge ((digits 0).val : ℝ)) hb.le
    exact (not_le_of_gt hmem.2) (by simpa only [add_comm] using hdiv)

theorem prepend_maximal_not_halfOpen (base : ℕ) (hbase : 1 < base)
    (head : List (Fin base)) (first : Fin base) (hfirst : 0 < first.val) :
    infinitePathValue base hbase
        (prependDigits head (maximalTailDigits base hbase first hfirst)) ∉
      prefixHalfOpen base
        (prependDigits head (maximalTailDigits base hbase first hfirst))
        (head.length + 1) := by
  induction head with
  | nil => exact maximalTail_not_halfOpen_one base hbase first hfirst
  | cons digit rest ih =>
      intro hmem
      have hshift := halfOpen_shift_of_mem base hbase
        (prependDigits (digit :: rest) (maximalTailDigits base hbase first hfirst))
        (rest.length + 1) hmem
      have heq : shiftDigits base
          (prependDigits (digit :: rest) (maximalTailDigits base hbase first hfirst)) =
          prependDigits rest (maximalTailDigits base hbase first hfirst) := by
        funext n
        rfl
      rw [heq] at hshift
      exact ih hshift

theorem same_halfOpen_prefix_word (base : ℕ) (hbase : 1 < base)
    (left right : ℕ → Fin base) (width : ℕ) (x : ℝ)
    (hl : x ∈ prefixHalfOpen base left width)
    (hr : x ∈ prefixHalfOpen base right width) :
    infinitePrefixWord base left width = infinitePrefixWord base right width := by
  have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
  change _ ≤ _ ∧ _ < _ at hl hr
  have hll : (infinitePrefixWord base left width : ℝ) ≤
      x * (base : ℝ) ^ width := by
    exact (div_le_iff₀ hp).mp hl.1
  have hlu : x * (base : ℝ) ^ width <
      ((infinitePrefixWord base left width + 1 : ℕ) : ℝ) := by
    exact (lt_div_iff₀ hp).mp hl.2
  have hrl : (infinitePrefixWord base right width : ℝ) ≤
      x * (base : ℝ) ^ width := by
    exact (div_le_iff₀ hp).mp hr.1
  have hru : x * (base : ℝ) ^ width <
      ((infinitePrefixWord base right width + 1 : ℕ) : ℝ) := by
    exact (lt_div_iff₀ hp).mp hr.2
  push_cast at hlu hru
  have hleft : infinitePrefixWord base left width ≤
      infinitePrefixWord base right width := by
    by_contra hn
    have hn' : infinitePrefixWord base right width + 1 ≤
        infinitePrefixWord base left width := by omega
    have hnreal : ((infinitePrefixWord base right width + 1 : ℕ) : ℝ) ≤
        (infinitePrefixWord base left width : ℝ) := by exact_mod_cast hn'
    push_cast at hnreal
    linarith
  have hright : infinitePrefixWord base right width ≤
      infinitePrefixWord base left width := by
    by_contra hn
    have hn' : infinitePrefixWord base left width + 1 ≤
        infinitePrefixWord base right width := by omega
    have hnreal : ((infinitePrefixWord base left width + 1 : ℕ) : ℝ) ≤
        (infinitePrefixWord base right width : ℝ) := by exact_mod_cast hn'
    push_cast at hnreal
    linarith
  omega

theorem halfOpen_digit_path_unique (base : ℕ) (hbase : 1 < base)
    (left right : ℕ → Fin base)
    (hvalue : infinitePathValue base hbase left = infinitePathValue base hbase right)
    (hl : ∀ width, infinitePathValue base hbase left ∈ prefixHalfOpen base left width)
    (hr : ∀ width, infinitePathValue base hbase right ∈ prefixHalfOpen base right width) :
    left = right := by
  have hword (width : ℕ) :
      infinitePrefixWord base left width = infinitePrefixWord base right width := by
    apply same_halfOpen_prefix_word base hbase left right width
      (infinitePathValue base hbase left) (hl width)
    rw [hvalue]
    exact hr width
  funext n
  have hsucc := hword (n + 1)
  have hprev := hword n
  rw [infinitePrefixWord_succ, infinitePrefixWord_succ, hprev] at hsucc
  apply Fin.ext
  omega


def dropDigits (base : ℕ) (digits : ℕ → Fin base) (offset : ℕ) : ℕ → Fin base :=
  fun n => digits (offset + n)

theorem pathValue_prefix (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (width : ℕ) :
    infinitePathValue base hbase digits =
      ((infinitePrefixWord base digits width : ℝ) +
        infinitePathValue base hbase (dropDigits base digits width)) /
        (base : ℝ) ^ width := by
  induction width with
  | zero =>
      simp [infinitePrefixWord]
      congr 1
      funext n
      simp [dropDigits]
  | succ width ih =>
      have htail := infinitePathValue_shift base hbase (dropDigits base digits width)
      have hshift : shiftDigits base (dropDigits base digits width) =
          dropDigits base digits (width + 1) := by
        funext n
        change digits (width + (n + 1)) = digits (width + 1 + n)
        congr 1
        omega
      rw [hshift] at htail
      have hzero : (dropDigits base digits width) 0 = digits width := by rfl
      rw [hzero] at htail
      rw [ih, htail, infinitePrefixWord_succ, pow_succ]
      push_cast
      have hb : (0 : ℝ) < base := by exact_mod_cast (by omega : 0 < base)
      have hp : (0 : ℝ) < (base : ℝ) ^ width := by positivity
      field_simp
      ring

theorem periodic_path_fraction (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (period : ℕ) (hperiod : 0 < period)
    (hrepeat : ∀ n, digits (n + period) = digits n) :
    infinitePathValue base hbase digits =
      (infinitePrefixWord base digits period : ℝ) /
        ((base : ℝ) ^ period - 1) := by
  have hdrop : dropDigits base digits period = digits := by
    funext n
    change digits (period + n) = digits n
    rw [Nat.add_comm]
    exact hrepeat n
  have hvalue := pathValue_prefix base hbase digits period
  rw [hdrop] at hvalue
  have hB : (0 : ℝ) < (base : ℝ) ^ period := by positivity
  have hB1 : (1 : ℝ) < (base : ℝ) ^ period := by
    have hb : (1 : ℝ) < (base : ℝ) := by exact_mod_cast hbase
    exact one_lt_pow₀ hb hperiod.ne'
  have hq : (0 : ℝ) < (base : ℝ) ^ period - 1 := by linarith
  apply (eq_div_iff hq.ne').2
  have hmul := (eq_div_iff hB.ne').mp hvalue
  nlinarith

theorem periodic_path_is_rational (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (period : ℕ) (hperiod : 0 < period)
    (hrepeat : ∀ n, digits (n + period) = digits n) :
    ∃ value : ℚ, (value : ℝ) = infinitePathValue base hbase digits := by
  refine ⟨(infinitePrefixWord base digits period : ℚ) /
    ((base : ℚ) ^ period - 1), ?_⟩
  rw [periodic_path_fraction base hbase digits period hperiod hrepeat]
  norm_cast

theorem eventual_path_fraction (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (transient period : ℕ) (hperiod : 0 < period)
    (hrepeat : ∀ n, digits (transient + n + period) = digits (transient + n)) :
    infinitePathValue base hbase digits =
      ((infinitePrefixWord base digits transient : ℝ) +
        (infinitePrefixWord base (dropDigits base digits transient) period : ℝ) /
          ((base : ℝ) ^ period - 1)) /
        (base : ℝ) ^ transient := by
  have htail : ∀ n,
      dropDigits base digits transient (n + period) =
        dropDigits base digits transient n := by
    intro n
    change digits (transient + (n + period)) = digits (transient + n)
    rw [← Nat.add_assoc]
    exact hrepeat n
  rw [pathValue_prefix base hbase digits transient,
    periodic_path_fraction base hbase (dropDigits base digits transient)
      period hperiod htail]

theorem eventual_path_is_rational (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base) (transient period : ℕ) (hperiod : 0 < period)
    (hrepeat : ∀ n, digits (transient + n + period) = digits (transient + n)) :
    ∃ value : ℚ, (value : ℝ) = infinitePathValue base hbase digits := by
  refine ⟨((infinitePrefixWord base digits transient : ℚ) +
    (infinitePrefixWord base (dropDigits base digits transient) period : ℚ) /
      ((base : ℚ) ^ period - 1)) / (base : ℚ) ^ transient, ?_⟩
  rw [eventual_path_fraction base hbase digits transient period hperiod hrepeat]
  norm_cast

def finiteCyclicPath (base length : ℕ) (hlength : 0 < length)
    (word : Fin length → Fin base) : ℕ → Fin base :=
  fun n => word ⟨n % length, Nat.mod_lt n hlength⟩

theorem finiteCyclicPath_periodic (base length : ℕ) (hlength : 0 < length)
    (word : Fin length → Fin base) (n : ℕ) :
    finiteCyclicPath base length hlength word (n + length) =
      finiteCyclicPath base length hlength word n := by
  unfold finiteCyclicPath
  congr 1
  apply Fin.ext
  simp

theorem finite_cyclic_word_rational (base length : ℕ) (hbase : 1 < base)
    (hlength : 0 < length) (word : Fin length → Fin base) :
    infinitePathValue base hbase (finiteCyclicPath base length hlength word) =
      (infinitePrefixWord base (finiteCyclicPath base length hlength word) length : ℝ) /
        ((base : ℝ) ^ length - 1) := by
  exact periodic_path_fraction base hbase _ length hlength
    (finiteCyclicPath_periodic base length hlength word)

theorem finite_cyclic_word_is_rational (base length : ℕ) (hbase : 1 < base)
    (hlength : 0 < length) (word : Fin length → Fin base) :
    ∃ value : ℚ,
      (value : ℝ) = infinitePathValue base hbase (finiteCyclicPath base length hlength word) := by
  exact periodic_path_is_rational base hbase _ length hlength
    (finiteCyclicPath_periodic base length hlength word)



def canonicalDigitPath (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) : ℕ → Fin base :=
  fun index => ⟨trajectoryDigit modulus base start index, by
    unfold trajectoryDigit
    simpa only [pow_one] using word_value_fits_width modulus base 1
      (((wordSuccessor modulus base 1)^[index]) start) (by omega : 0 < base)⟩

theorem canonical_prefix_word (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) (width : ℕ) :
    infinitePrefixWord base (canonicalDigitPath modulus base hbase start) width =
      wordValue modulus base width start := by
  rw [← trajectory_digit_word_eq_quotient]
  induction width with
  | zero => simp [infinitePrefixWord, trajectoryDigitWord]
  | succ width ih =>
      rw [infinitePrefixWord_succ, trajectory_digit_word_succ, ih]
      rfl

theorem canonical_fraction_in_halfOpen (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) (width : ℕ) :
    ((start.val : ℝ) / (modulus : ℝ)) ∈
      prefixHalfOpen base (canonicalDigitPath modulus base hbase start) width := by
  have hqpos : (0 : ℝ) < modulus := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) start.isLt)
  have hBpos : (0 : ℝ) < (base : ℝ) ^ width := by positivity
  have hbalNat := word_balance modulus base width start
  have hbal : (modulus : ℝ) * (wordValue modulus base width start : ℝ) +
      ((wordSuccessor modulus base width start).val : ℝ) =
      (base : ℝ) ^ width * (start.val : ℝ) := by exact_mod_cast hbalNat
  have hr : ((wordSuccessor modulus base width start).val : ℝ) < modulus := by
    exact_mod_cast (wordSuccessor modulus base width start).isLt
  rw [prefixHalfOpen, prefixLower, prefixUpper, canonical_prefix_word]
  change _ ≤ _ ∧ _ < _
  constructor
  · apply (div_le_div_iff₀ hBpos hqpos).2
    nlinarith [show 0 ≤ ((wordSuccessor modulus base width start).val : ℝ) by positivity]
  · apply (div_lt_div_iff₀ hqpos hBpos).2
    push_cast
    nlinarith

theorem canonical_fraction_value (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) :
    infinitePathValue base hbase (canonicalDigitPath modulus base hbase start) =
      (start.val : ℝ) / (modulus : ℝ) := by
  apply prefixClosed_unique base hbase (canonicalDigitPath modulus base hbase start)
    (fun width => infinitePathValue_mem base hbase _ width)
  intro width
  have hhalf := canonical_fraction_in_halfOpen modulus base hbase start width
  change _ ≤ _ ∧ _ < _ at hhalf
  change _ ≤ _ ∧ _ ≤ _
  exact ⟨hhalf.1, hhalf.2.le⟩

theorem canonical_path_eventually_periodic (modulus base : ℕ) (hbase : 1 < base)
    (start : Fin modulus) :
    ∃ transient period : ℕ, 0 < period ∧
      ∀ n, canonicalDigitPath modulus base hbase start (transient + n + period) =
        canonicalDigitPath modulus base hbase start (transient + n) := by
  obtain ⟨transient, period, hperiod, hdigits⟩ :=
    canonical_digits_eventually_periodic modulus base start
  refine ⟨transient, period, hperiod, ?_⟩
  intro n
  apply Fin.ext
  exact hdigits n


theorem rational_unit_fraction_state (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ modulus : ℕ, ∃ start : Fin modulus,
      q = (start.val : ℚ) / (modulus : ℚ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hfrac : (q.num : ℚ) / (q.den : ℚ) < 1 := by
    simpa only [Rat.num_div_den] using hq1
  have hnumdenQ : (q.num : ℚ) < (q.den : ℚ) :=
    (div_lt_one hden).mp hfrac
  have hnumden : q.num < (q.den : ℤ) := by exact_mod_cast hnumdenQ
  have hn : q.num.toNat < q.den := by omega
  refine ⟨q.den, ⟨q.num.toNat, hn⟩, ?_⟩
  change q = (q.num.toNat : ℚ) / (q.den : ℚ)
  have hcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum)
  rw [hcast]
  exact q.num_div_den.symm

theorem rational_has_greedy_eventual_path (base : ℕ) (hbase : 1 < base)
    (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ digits : ℕ → Fin base,
      infinitePathValue base hbase digits = (q : ℝ) ∧
      (∀ width, infinitePathValue base hbase digits ∈
        prefixHalfOpen base digits width) ∧
      ∃ transient period : ℕ, 0 < period ∧
        ∀ n, digits (transient + n + period) = digits (transient + n) := by
  obtain ⟨modulus, start, hq⟩ := rational_unit_fraction_state q hq0 hq1
  refine ⟨canonicalDigitPath modulus base hbase start, ?_, ?_, ?_⟩
  · rw [canonical_fraction_value]
    have hqR := congrArg (fun r : ℚ => (r : ℝ)) hq
    push_cast at hqR
    exact hqR.symm
  · intro width
    rw [canonical_fraction_value]
    exact canonical_fraction_in_halfOpen modulus base hbase start width
  · exact canonical_path_eventually_periodic modulus base hbase start

theorem greedy_path_rational_iff_eventually_periodic (base : ℕ) (hbase : 1 < base)
    (digits : ℕ → Fin base)
    (hgreedy : ∀ width,
      infinitePathValue base hbase digits ∈ prefixHalfOpen base digits width) :
    (∃ q : ℚ, (q : ℝ) = infinitePathValue base hbase digits) ↔
      ∃ transient period : ℕ, 0 < period ∧
        ∀ n, digits (transient + n + period) = digits (transient + n) := by
  constructor
  · rintro ⟨q, hq⟩
    have hunit := hgreedy 0
    have hx0 : (0 : ℝ) ≤ infinitePathValue base hbase digits := by
      simpa [prefixHalfOpen, prefixLower, prefixUpper, infinitePrefixWord] using hunit.1
    have hx1 : infinitePathValue base hbase digits < 1 := by
      simpa [prefixHalfOpen, prefixLower, prefixUpper, infinitePrefixWord] using hunit.2
    have hq0 : (0 : ℚ) ≤ q := by
      exact_mod_cast (show (0 : ℝ) ≤ (q : ℝ) by rw [hq]; exact hx0)
    have hq1 : q < (1 : ℚ) := by
      exact_mod_cast (show (q : ℝ) < 1 by rw [hq]; exact hx1)
    obtain ⟨canonical, hvalue, hcanonical, transient, period, hperiod, hrepeat⟩ :=
      rational_has_greedy_eventual_path base hbase q hq0 hq1
    have heq : digits = canonical :=
      halfOpen_digit_path_unique base hbase digits canonical (hq.symm.trans hvalue.symm)
        hgreedy hcanonical
    rw [heq]
    exact ⟨transient, period, hperiod, hrepeat⟩
  · rintro ⟨transient, period, hperiod, hrepeat⟩
    exact eventual_path_is_rational base hbase digits transient period hperiod hrepeat

end Continuance.NumberOcean
