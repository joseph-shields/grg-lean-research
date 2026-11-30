import Continuance.NumberOcean.WordBinCount
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
/-!
# Complete nonzero orbit and word language modulo 1553

Source: PUB01, Section "An exact boundary between local words and whole paths",
source paper.tex lines 329–348. All claims use exact arithmetic.
-/

namespace Continuance.NumberOcean

set_option maxRecDepth 10000 in
/-- Exact modular residues used by the order certificate. -/
theorem mod1553_order_certificate :
    (10 : ZMod 1553) ^ 1552 = 1 ∧
      (10 : ZMod 1553) ^ 776 = 1552 ∧
        (10 : ZMod 1553) ^ 16 = 1165 := by
  decide

set_option maxRecDepth 10000 in
/-- The multiplier ten has a certified full order modulo 1553. -/
theorem mod1553_order : orderOf (10 : ZMod 1553) = 1552 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide
  · intro p hp hdiv
    have hfactor : 1552 = 2 ^ 4 * 97 := by norm_num
    rw [hfactor] at hdiv
    rcases (hp.dvd_mul).mp hdiv with h | h
    · have h : p ∣ 2 := hp.dvd_of_dvd_pow h
      have h : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
      subst p
      decide
    · have h : p = 97 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
      subst p
      decide

/-- The first 1552 powers of ten, starting at state one. -/
def mod1553Orbit : Finset (ZMod 1553) :=
  (Finset.range 1552).image (fun n => (10 : ZMod 1553) ^ n)

/-- The powers before return are pairwise distinct. -/
theorem mod1553_orbit_card : mod1553Orbit.card = 1552 := by
  unfold mod1553Orbit
  rw [Finset.card_image_of_injOn]
  · simp
  · intro a ha b hb heq
    exact (pow_injOn_Iio_orderOf (x := (10 : ZMod 1553)))
      (by simpa [mod1553_order] using ha)
      (by simpa [mod1553_order] using hb) heq

/-- The multiplier orbit visits every nonzero residue exactly once. -/
theorem mod1553_orbit_all_nonzero :
    mod1553Orbit = Finset.univ.erase (0 : ZMod 1553) := by
  have hnontrivial : Nontrivial (ZMod 1553) :=
    ZMod.nontrivial_iff.mpr (by decide)
  have hunit : IsUnit (10 : ZMod 1553) :=
    (ZMod.isUnit_iff_coprime 10 1553).2 (by decide)
  have hsubset : mod1553Orbit ⊆ Finset.univ.erase (0 : ZMod 1553) := by
    intro state hmem
    rcases Finset.mem_image.mp hmem with ⟨n, _, rfl⟩
    have hpow : (10 : ZMod 1553) ^ n ≠ 0 :=
      @IsUnit.ne_zero _ _ hnontrivial _ (hunit.pow n)
    simp [hpow]
  apply Finset.eq_of_subset_of_card_le hsubset
  simp [mod1553_orbit_card]

/-- The power orbit is the actual one-digit remainder-update orbit. -/
theorem mod1553_orbit_matches_successor (n : ℕ) :
    (successor 1553 10)^[n] 1 = ((10 : ZMod 1553) ^ n).val := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      simp only [successor, ZMod.val_mul]
      rw [Nat.mul_comm]
      have hten : (10 : ZMod 1553).val = 10 := by decide
      rw [hten]

/-- The canonical integers in the orbit are exactly 1 through 1552. -/
theorem mod1553_orbit_values :
    mod1553Orbit.image ZMod.val = Finset.Ico 1 1553 := by
  rw [mod1553_orbit_all_nonzero]
  ext r
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_Ico]
  constructor
  · rintro ⟨state, hnonzero, rfl⟩
    have hval : state.val ≠ 0 := by
      intro h
      apply hnonzero
      exact (ZMod.val_eq_zero state).mp h
    exact ⟨Nat.pos_of_ne_zero hval, ZMod.val_lt state⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨(r : ZMod 1553), ?_, ?_⟩
    · intro hzero
      have hrzero : r = 0 := by
        have := congrArg ZMod.val hzero
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using this
      omega
    · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- The distinct width-k words on all nonzero canonical states. -/
def mod1553Language (width : ℕ) : Finset ℕ :=
  (Finset.Ico 1 1553).image
    (fun state => emittedQuotient 1553 (10 ^ width) state)

/-- Every word occurs at widths zero through three. -/
theorem mod1553_small_word_attained (width word : ℕ)
    (hwidth : width ≤ 3) (hword : word < 10 ^ width) :
    ∃ state, 0 < state ∧ state < 1553 ∧
      emittedQuotient 1553 (10 ^ width) state = word := by
  have hbase : 0 < 10 ^ width := pow_pos (by decide) _
  have hsmall : 10 ^ width < 1553 := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hwidth
    norm_num at hpow
    omega
  by_cases hzero : word = 0
  · subst word
    refine ⟨1, by decide, by decide, ?_⟩
    simp [emittedQuotient, Nat.div_eq_of_lt hsmall]
  · have hcount := word_bin_count_floor_or_ceil 1553 10 width word
        (by decide) (by decide) hword
    have hfloor : 0 < 1553 / (10 ^ width) := Nat.div_pos (by omega) hbase
    have hcard : 0 < (wordBinStates 1553 10 width word).card := by
      rcases hcount with h | h <;> omega
    obtain ⟨state, hstate⟩ := Finset.card_pos.mp hcard
    have hrange : state < 1553 := Finset.mem_range.mp (Finset.mem_filter.mp hstate).1
    have hprinted := (Finset.mem_filter.mp hstate).2
    have hpos : 0 < state := by
      by_contra hn
      have heq : state = 0 := by omega
      subst state
      simp [emittedQuotient] at hprinted
      exact hzero hprinted.symm
    exact ⟨state, hpos, hrange, hprinted⟩

/-- The exact width-k word count on all nonzero states. -/
theorem mod1553_language_count (width : ℕ) :
    (mod1553Language width).card = min (10 ^ width) 1552 := by
  by_cases hsmall : width ≤ 3
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hsmall
    have hbound : 10 ^ width ≤ 1552 := by norm_num at hpow; omega
    have heq : mod1553Language width = Finset.range (10 ^ width) := by
      ext word
      simp only [mod1553Language, Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨state, ⟨_, hstate⟩, rfl⟩
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1553)).2
        exact Nat.mul_lt_mul_of_pos_left hstate (pow_pos (by decide : 0 < 10) _)
      · intro hw
        obtain ⟨state, hpos, hlt, hword⟩ :=
          mod1553_small_word_attained width word hsmall hw
        exact ⟨state, ⟨hpos, hlt⟩, hword⟩
    rw [heq, Finset.card_range, Nat.min_eq_left hbound]
  · have hwidth : 4 ≤ width := by omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) hwidth
    have hspan : 1553 ≤ 10 ^ width := by norm_num at hpow; omega
    have hinj : Set.InjOn
        (fun state => emittedQuotient 1553 (10 ^ width) state)
        (Finset.Ico 1 1553 : Set ℕ) := by
      intro first hfirst second hsecond heq
      have hf : first < 1553 := (Finset.mem_Ico.mp hfirst).2
      have hs : second < 1553 := (Finset.mem_Ico.mp hsecond).2
      have hfin : (⟨first, hf⟩ : Fin 1553) = ⟨second, hs⟩ :=
        (word_injective_of_span 1553 (10 ^ width) hspan) heq
      exact congrArg Fin.val hfin
    unfold mod1553Language
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have hbound : 1552 ≤ 10 ^ width := by omega
    exact (Nat.min_eq_right hbound).symm

/-- The words read directly from the certified power orbit. -/
def mod1553OrbitLanguage (width : ℕ) : Finset ℕ :=
  mod1553Orbit.image
    (fun state => emittedQuotient 1553 (10 ^ width) state.val)

/-- The power-orbit language equals the nonzero-state language. -/
theorem mod1553_orbit_language_eq (width : ℕ) :
    mod1553OrbitLanguage width = mod1553Language width := by
  calc
    mod1553OrbitLanguage width =
        (mod1553Orbit.image ZMod.val).image
          (fun state => emittedQuotient 1553 (10 ^ width) state) := by
            simp [mod1553OrbitLanguage, Finset.image_image, Function.comp_def]
    _ = mod1553Language width := by rw [mod1553_orbit_values]; rfl

/-- The source width-k formula for the actual orbit. -/
theorem mod1553_orbit_language_count (width : ℕ) :
    (mod1553OrbitLanguage width).card = min (10 ^ width) 1552 := by
  rw [mod1553_orbit_language_eq, mod1553_language_count]

/-- Every attained four-digit word is at least six. -/
theorem mod1553_four_digit_word_lower_bound (word : ℕ)
    (hword : word ∈ mod1553OrbitLanguage 4) : 6 ≤ word := by
  rw [mod1553_orbit_language_eq] at hword
  obtain ⟨state, hstate, rfl⟩ := Finset.mem_image.mp hword
  have hpos : 1 ≤ state := (Finset.mem_Ico.mp hstate).1
  change 6 ≤ 10000 * state / 1553
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1553)).2
  nlinarith

/-- The first positive orbit state prints four-digit word 0006. -/
theorem mod1553_four_digit_six_attained :
    6 ∈ mod1553OrbitLanguage 4 := by
  rw [mod1553_orbit_language_eq]
  refine Finset.mem_image.mpr ⟨1, ?_, ?_⟩
  · simp
  · decide

/-- Four-digit word 0000 does not occur on the orbit. -/
theorem mod1553_four_digit_zero_absent :
    0 ∉ mod1553OrbitLanguage 4 := by
  intro h
  have hbound := mod1553_four_digit_word_lower_bound 0 h
  omega

/-- Three-digit word 000 does occur on the orbit. -/
theorem mod1553_three_digit_zero_attained :
    0 ∈ mod1553OrbitLanguage 3 := by
  rw [mod1553_orbit_language_eq]
  refine Finset.mem_image.mpr ⟨1, ?_, ?_⟩
  · simp
  · decide

/-- An actual one-digit transition has word zero at both ends. -/
theorem mod1553_one_digit_zero_self_edge :
    ∃ state ∈ mod1553Orbit,
      emittedQuotient 1553 10 state.val = 0 ∧
        emittedQuotient 1553 10 ((10 : ZMod 1553) * state).val = 0 := by
  refine ⟨1, ?_, by decide, by decide⟩
  unfold mod1553Orbit
  exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩

/-- No positive initial state has four successive zero digits. -/
theorem mod1553_no_four_zero_digits (state : ℕ) (hstate : 0 < state)
    (hfirst : emittedQuotient 1553 10 state = 0)
    (hsecond : emittedQuotient 1553 10 (successor 1553 10 state) = 0)
    (hthird : emittedQuotient 1553 10
      (successor 1553 10 (successor 1553 10 state)) = 0)
    (hfourth : emittedQuotient 1553 10
      (successor 1553 10 (successor 1553 10
        (successor 1553 10 state))) = 0) : False := by
  have h10 : 10 * state < 1553 := by
    simp only [emittedQuotient] at hfirst
    have := (Nat.div_eq_zero_iff.mp hfirst)
    omega
  have hs1 : successor 1553 10 state = 10 * state := by
    simp [successor, Nat.mod_eq_of_lt h10]
  rw [hs1] at hsecond hthird hfourth
  have h100 : 100 * state < 1553 := by
    simp only [emittedQuotient] at hsecond
    rcases Nat.div_eq_zero_iff.mp hsecond with h | h
    · omega
    · nlinarith
  have hs2 : successor 1553 10 (10 * state) = 100 * state := by
    have h : 10 * (10 * state) < 1553 := by nlinarith
    simp [successor, Nat.mod_eq_of_lt h]
    ring
  rw [hs2] at hthird hfourth
  have h1000 : 1000 * state < 1553 := by
    simp only [emittedQuotient] at hthird
    rcases Nat.div_eq_zero_iff.mp hthird with h | h
    · omega
    · nlinarith
  have hs3 : successor 1553 10 (100 * state) = 1000 * state := by
    have h : 10 * (100 * state) < 1553 := by nlinarith
    simp [successor, Nat.mod_eq_of_lt h]
    ring
  rw [hs3] at hfourth
  simp only [emittedQuotient] at hfourth
  have h10000 : 10000 * state < 1553 := by
    rcases Nat.div_eq_zero_iff.mp hfourth with h | h
    · omega
    · nlinarith
  nlinarith

end Continuance.NumberOcean
