import Continuance.NumberOcean.QuadraticCarrier
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # GRG T3: golden continuation is the existing unit-copy recurrence

Source: condensed construction v0.15, T3; atlas T3a–b.
The state update is definitionally NumberOcean.advance at coefficient one.
-/

namespace Continuance.GRG

noncomputable section

/-- The same retained/forward update already formalized in Number Ocean. -/
abbrev copyUpdate : ℝ × ℝ → ℝ × ℝ := Continuance.NumberOcean.advance 1

theorem copy_update_coordinates (state : ℝ × ℝ) :
    copyUpdate state = (state.2, state.1 + state.2) := by
  simp [copyUpdate, Continuance.NumberOcean.advance]

theorem copy_update_reversible (state : ℝ × ℝ) :
    Continuance.NumberOcean.reverse 1 (copyUpdate state) = state :=
  Continuance.NumberOcean.reverse_after_continue 1 state

def goldenShare : ℝ := Real.goldenRatio⁻¹

theorem golden_share_equation : goldenShare ^ 2 + goldenShare = 1 := by
  unfold goldenShare
  rw [Real.inv_goldenRatio]
  nlinarith [Real.goldenConj_sq]

theorem golden_ratio_eq_share_add_one : Real.goldenRatio = goldenShare + 1 := by
  unfold goldenShare
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

def ratioUpdate (x : ℝ) : ℝ := 1 / (1 + x)

def goldenContrast (x : ℝ) : ℝ :=
  (x - goldenShare) / (x + Real.goldenRatio)

theorem positive_copy_ratio (P F : ℝ) (hF : 0 < F) (hP : 0 < P) :
    (copyUpdate (P, F)).1 / (copyUpdate (P, F)).2 = ratioUpdate (P / F) := by
  rw [copy_update_coordinates]
  dsimp [ratioUpdate]
  have hsum : P + F ≠ 0 := ne_of_gt (add_pos hP hF)
  field_simp
  ring

theorem golden_contrast_step (x : ℝ) (hx : 0 < x) :
    goldenContrast (ratioUpdate x) = -goldenShare ^ 2 * goldenContrast x := by
  have ha : 0 < goldenShare := inv_pos.mpr Real.goldenRatio_pos
  have hstep : 0 < ratioUpdate x := by unfold ratioUpdate; positivity
  have hden : x + Real.goldenRatio ≠ 0 := ne_of_gt (add_pos hx Real.goldenRatio_pos)
  have hden' : ratioUpdate x + Real.goldenRatio ≠ 0 :=
    ne_of_gt (add_pos hstep Real.goldenRatio_pos)
  have hx1 : 1 + x ≠ 0 := ne_of_gt (by linarith)
  unfold goldenContrast
  rw [golden_ratio_eq_share_add_one] at *
  dsimp [ratioUpdate] at *
  field_simp
  linear_combination
    (goldenShare ^ 2 * (-x - 1) + goldenShare * (x ^ 2 + x - 1) - x - 1) *
      golden_share_equation

theorem golden_ratio_orbit_positive (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < ratioUpdate^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold ratioUpdate
      positivity

theorem golden_contrast_iterate (x : ℝ) (hx : 0 < x) (n : ℕ) :
    goldenContrast (ratioUpdate^[n] x) =
      (-goldenShare ^ 2) ^ n * goldenContrast x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply',
        golden_contrast_step _ (golden_ratio_orbit_positive x hx n), ih]
      ring

theorem golden_fixed_point_has_zero_contrast : goldenContrast goldenShare = 0 := by
  simp [goldenContrast]

theorem golden_contrast_nonzero (x : ℝ) (hx : 0 < x) (hfixed : x ≠ goldenShare) :
    goldenContrast x ≠ 0 := by
  exact div_ne_zero (sub_ne_zero.mpr hfixed)
    (ne_of_gt (add_pos hx Real.goldenRatio_pos))

/-- The exact orbit formula recovers the printed logarithmic occurrence count. -/
theorem golden_occurrence_readout (x : ℝ) (hx : 0 < x)
    (hfixed : x ≠ goldenShare) (n : ℕ) :
    (n : ℝ) = Real.log (|goldenContrast x| /
      |goldenContrast (ratioUpdate^[n] x)|) / (2 * Real.log Real.goldenRatio) := by
  have ha : goldenShare ≠ 0 := inv_ne_zero Real.goldenRatio_ne_zero
  have hbase : goldenShare ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hc : |goldenContrast x| ≠ 0 := abs_ne_zero.mpr (golden_contrast_nonzero x hx hfixed)
  have hlog : Real.log Real.goldenRatio ≠ 0 :=
    ne_of_gt (Real.log_pos Real.one_lt_goldenRatio)
  rw [golden_contrast_iterate x hx n, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (sq_nonneg goldenShare),
    Real.log_div hc (mul_ne_zero (pow_ne_zero n hbase) hc),
    Real.log_mul (pow_ne_zero n hbase) hc, Real.log_pow, Real.log_pow]
  unfold goldenShare
  rw [Real.log_inv]
  field_simp
  ring

theorem golden_share_fixed : ratioUpdate goldenShare = goldenShare := by
  have ha : 0 < goldenShare := inv_pos.mpr Real.goldenRatio_pos
  unfold ratioUpdate
  apply (div_eq_iff (ne_of_gt (by linarith : 0 < 1 + goldenShare))).mpr
  nlinarith [golden_share_equation]

theorem golden_fixed_orbit (n : ℕ) : ratioUpdate^[n] goldenShare = goldenShare := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, golden_share_fixed]

theorem golden_no_nonfixed_period (x : ℝ) (hx : 0 < x) (hfixed : x ≠ goldenShare)
    (n : ℕ) (hn : n ≠ 0) : ratioUpdate^[n] x ≠ x := by
  intro hreturn
  have hcount := golden_occurrence_readout x hx hfixed n
  rw [hreturn, div_self (abs_ne_zero.mpr (golden_contrast_nonzero x hx hfixed))] at hcount
  simp only [Real.log_one, zero_div] at hcount
  exact hn (by exact_mod_cast hcount)

/-- Source polar factors of the existing copy update, audit §45.4. -/
def goldenFlip (state : ℝ × ℝ) : ℝ × ℝ :=
  ((-state.1 + 2 * state.2) / Real.sqrt 5,
    (2 * state.1 + state.2) / Real.sqrt 5)

def goldenStretch (state : ℝ × ℝ) : ℝ × ℝ :=
  ((2 * state.1 + state.2) / Real.sqrt 5,
    (state.1 + 3 * state.2) / Real.sqrt 5)

theorem golden_flip_involution (state : ℝ × ℝ) : goldenFlip (goldenFlip state) = state := by
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < Real.sqrt 5)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext <;> dsimp [goldenFlip] <;> field_simp <;> simp only [hs2] <;> ring

theorem golden_flip_stretch (state : ℝ × ℝ) :
    goldenFlip (goldenStretch state) = copyUpdate state := by
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < Real.sqrt 5)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [copy_update_coordinates]
  ext <;> dsimp [goldenFlip, goldenStretch] <;> field_simp <;> simp only [hs2] <;> ring

theorem golden_stretch_flip (state : ℝ × ℝ) :
    goldenStretch (goldenFlip state) = copyUpdate state := by
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < Real.sqrt 5)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [copy_update_coordinates]
  ext <;> dsimp [goldenFlip, goldenStretch] <;> field_simp <;> simp only [hs2] <;> ring

theorem golden_copy_square_is_stretch_square (state : ℝ × ℝ) :
    copyUpdate (copyUpdate state) = goldenStretch (goldenStretch state) := by
  calc
    _ = goldenFlip (goldenStretch (goldenFlip (goldenStretch state))) := by
      simp only [golden_flip_stretch]
    _ = goldenFlip (goldenFlip (goldenStretch (goldenStretch state))) := by
      rw [golden_stretch_flip, golden_flip_stretch]
    _ = _ := golden_flip_involution _

theorem golden_flip_preserves_squared_norm (state : ℝ × ℝ) :
    (goldenFlip state).1 ^ 2 + (goldenFlip state).2 ^ 2 = state.1 ^ 2 + state.2 ^ 2 := by
  have hs : Real.sqrt 5 ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < Real.sqrt 5)
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [goldenFlip]
  field_simp
  nlinarith

theorem golden_stretch_symmetric (u v : ℝ × ℝ) :
    u.1 * (goldenStretch v).1 + u.2 * (goldenStretch v).2 =
      (goldenStretch u).1 * v.1 + (goldenStretch u).2 * v.2 := by
  dsimp [goldenStretch]
  ring

theorem golden_stretch_positive (state : ℝ × ℝ) (hstate : state ≠ (0, 0)) :
    0 < state.1 * (goldenStretch state).1 + state.2 * (goldenStretch state).2 := by
  have hquad : 0 < 2 * state.1 ^ 2 + 2 * state.1 * state.2 + 3 * state.2 ^ 2 := by
    by_contra h
    have h1 := sq_nonneg (state.1 + state.2)
    have h2 := sq_nonneg state.1
    have h3 := sq_nonneg state.2
    have hz1 : state.1 = 0 := by nlinarith
    have hz2 : state.2 = 0 := by nlinarith
    exact hstate (Prod.ext hz1 hz2)
  have heq : state.1 * (goldenStretch state).1 + state.2 * (goldenStretch state).2 =
      (2 * state.1 ^ 2 + 2 * state.1 * state.2 + 3 * state.2 ^ 2) / Real.sqrt 5 := by
    dsimp [goldenStretch]
    ring
  rw [heq]
  exact div_pos hquad (by positivity)

/-- Both algebraic fixed ratios of the unit-copy update (GRG v1.1, T3). -/
theorem ratio_update_fixed_iff (x : ℝ) :
    ratioUpdate x = x ↔ x = goldenShare ∨ x = -Real.goldenRatio := by
  constructor
  · intro h
    change 1 / (1 + x) = x at h
    have hd : 1 + x ≠ 0 := by
      intro hz
      have hzero : (0 : ℝ) = x := by simpa [hz] using h
      linarith
    have hmul : 1 = x * (1 + x) := (div_eq_iff hd).mp h
    have hprod : (x - goldenShare) * (x + Real.goldenRatio) = 0 := by
      rw [golden_ratio_eq_share_add_one]
      calc
        _ = x * (1 + x) - (goldenShare ^ 2 + goldenShare) := by ring
        _ = 0 := by rw [← hmul, golden_share_equation]; ring
    rcases mul_eq_zero.mp hprod with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact golden_share_fixed
    · unfold ratioUpdate
      have hd : 1 + -Real.goldenRatio ≠ 0 :=
        ne_of_lt (by linarith [Real.one_lt_goldenRatio])
      apply (div_eq_iff hd).mpr
      rw [golden_ratio_eq_share_add_one]
      nlinarith [golden_share_equation]

/-- The positive fixed ratio is unique. -/
theorem positive_ratio_fixed_iff (x : ℝ) (hx : 0 < x) :
    ratioUpdate x = x ↔ x = goldenShare := by
  rw [ratio_update_fixed_iff]
  constructor
  · rintro (h | h)
    · exact h
    · rw [h] at hx
      linarith [Real.goldenRatio_pos]
  · exact Or.inl

end

end Continuance.GRG
