import Continuance.TidalReconstruction.OneChannelBounds
import Mathlib.Tactic

/-!
# PUB03 exact flat-caustic example

The source's minimum-Gram-eigenvalue formula is used on the plotted approach
interval `0 ≤ t < 1`. Outside that interval the minimum is `min ((1-t)^2) 1`.
-/

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.L2Operator

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

def causticScale (time : ℝ) : ℝ := 1 - time

def causticPosition (time : ℝ) : M3 :=
  Matrix.diagonal ![causticScale time, 1, 1]

def causticVelocity : M3 := Matrix.diagonal ![-1, 0, 0]

/-- The second physical derivative stays zero, including at the rank loss. -/
theorem caustic_velocity_hasDerivAt (time : ℝ) :
    HasDerivAt (fun _ : ℝ => causticVelocity) 0 time := by
  simpa using (hasDerivAt_const time causticVelocity)

def causticGram (time : ℝ) : M3 :=
  Matrix.diagonal ![(causticScale time) ^ 2, 1, 1]

def causticGramRate (time : ℝ) : M3 :=
  Matrix.diagonal ![-2 * causticScale time, 0, 0]

def causticGramSecond : M3 := Matrix.diagonal ![2, 0, 0]

def causticSecondError (epsilon : ℝ) : M3 :=
  Matrix.diagonal ![epsilon, 0, 0]

noncomputable def causticGramInverse (time : ℝ) : M3 :=
  Matrix.diagonal ![1 / (causticScale time) ^ 2, 1, 1]

noncomputable def causticTidalError (time epsilon : ℝ) : M3 :=
  Matrix.diagonal ![-epsilon / (2 * (causticScale time) ^ 2), 0, 0]

/-- The printed cloud is ballistic. -/
theorem caustic_position_hasDerivAt (time : ℝ) :
    HasDerivAt causticPosition causticVelocity time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert (hasDerivAt_const time (1 : ℝ)).sub (hasDerivAt_id time) using 1
    · funext x
      rfl
    · simp [causticVelocity]
  all_goals
    first
    | simpa [causticPosition, causticVelocity]
        using (hasDerivAt_const time (0 : ℝ))
    | simpa [causticPosition, causticVelocity]
        using (hasDerivAt_const time (1 : ℝ))

theorem caustic_position_zero_skew (time : ℝ) :
    relativeMotionPairing (causticPosition time) causticVelocity = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativeMotionPairing, causticPosition, causticVelocity]

theorem caustic_position_gram (time : ℝ) :
    (causticPosition time).transpose * causticPosition time =
      causticGram time := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [causticPosition, causticGram, Matrix.mul_apply,
      Fin.sum_univ_succ, pow_two]

theorem caustic_gram_hasDerivAt (time : ℝ) :
    HasDerivAt causticGram (causticGramRate time) time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert (((hasDerivAt_const time (1 : ℝ)).sub
      (hasDerivAt_id time)).pow 2) using 1
    · funext x
      rfl
    · simp [causticGramRate, causticScale]
  all_goals
    first
    | simpa [causticGram, causticGramRate]
        using (hasDerivAt_const time (0 : ℝ))
    | simpa [causticGram, causticGramRate]
        using (hasDerivAt_const time (1 : ℝ))

theorem caustic_gram_rate_hasDerivAt (time : ℝ) :
    HasDerivAt causticGramRate causticGramSecond time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert (((hasDerivAt_const time (1 : ℝ)).sub
      (hasDerivAt_id time)).const_mul (-2)) using 1 <;>
      simp [causticGramRate, causticGramSecond, causticScale]
  all_goals
    first
    | simpa [causticGramRate, causticGramSecond]
        using (hasDerivAt_const time (0 : ℝ))

theorem caustic_position_singular : causticPosition 1 =
    Matrix.diagonal ![(0 : ℝ), 1, 1] := by
  simp [causticPosition, causticScale]

theorem caustic_position_det_zero : (causticPosition 1).det = 0 := by
  rw [caustic_position_singular, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem caustic_position_not_unit : ¬ IsUnit (causticPosition 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, caustic_position_det_zero]
  simp

theorem caustic_gram_at_three : causticGram 3 =
    Matrix.diagonal ![(4 : ℝ), 1, 1] := by
  norm_num [causticGram, causticScale]

theorem caustic_gram_posDef {time : ℝ} (h : time < 1) :
    (causticGram time).PosDef := by
  unfold causticGram
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact sq_pos_of_pos (by dsimp [causticScale]; linarith)
  all_goals norm_num

/-- The displayed least-eigenvalue formula is valid on the approach interval. -/
theorem caustic_least_gram_eigenvalue {time : ℝ}
    (h0 : 0 ≤ time) (h1 : time < 1) :
    gramLeastEigenvalue (causticGram time) (caustic_gram_posDef h1) =
      (causticScale time) ^ 2 := by
  let positive := caustic_gram_posDef h1
  let least := gramLeastEigenvalue (causticGram time) positive
  have hScale : (causticScale time) ^ 2 ≤ 1 := by
    dsimp [causticScale]
    nlinarith [sq_nonneg time]
  have hSpectrum (x : ℝ) :
      x ∈ spectrum ℝ (causticGram time) ↔
        x = (causticScale time) ^ 2 ∨ x = 1 := by
    rw [causticGram, spectrum_diagonal]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hLeastSpectrum : least ∈ spectrum ℝ (causticGram time) := by
    rw [positive.isHermitian.spectrum_real_eq_range_eigenvalues]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp
      (Finset.min'_mem
        (Finset.univ.image positive.isHermitian.eigenvalues)
        (by simp : (Finset.univ.image positive.isHermitian.eigenvalues).Nonempty))
    exact ⟨i, hi⟩
  have hUpper : least ≤ (causticScale time) ^ 2 :=
    gram_least_eigenvalue_le_spectrum (causticGram time) positive _
      ((hSpectrum _).mpr (Or.inl rfl))
  have hLower : (causticScale time) ^ 2 ≤ least := by
    rcases (hSpectrum _).mp hLeastSpectrum with h | h
    · rw [h]
    · rw [h]
      exact hScale
  exact le_antisymm hUpper hLower

theorem caustic_gram_inverse {time : ℝ} (h : time ≠ 1) :
    (causticGram time)⁻¹ = causticGramInverse time := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [causticGram, causticGramInverse, causticScale,
      Matrix.mul_apply, Fin.sum_univ_succ];
    field_simp

/-- The unperturbed material operator vanishes despite the approaching rank loss. -/
theorem caustic_material_tide_zero {time : ℝ} (h : time ≠ 1) :
    materialTidalForm (causticGram time)⁻¹ (causticGramRate time)
      causticGramSecond 0 = 0 := by
  rw [caustic_gram_inverse h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [materialTidalForm, causticGramInverse, causticGramRate,
      causticGramSecond, causticScale];
    field_simp; nlinarith

/-- Exact K-only perturbation of the source material operator. -/
theorem caustic_material_tide_difference {time : ℝ}
    (epsilon : ℝ) :
    materialTidalForm (causticGram time)⁻¹ (causticGramRate time)
      (causticGramSecond + causticSecondError epsilon) 0 -
    materialTidalForm (causticGram time)⁻¹ (causticGramRate time)
      causticGramSecond 0 =
      -(1 / 2 : ℝ) • causticSecondError epsilon := by
  exact material_second_difference _ _ _ _ _

/-- In the diagonal physical frame the generalized tide error is printed. -/
theorem caustic_physical_tidal_error {time : ℝ}
    (h : time ≠ 1) (epsilon : ℝ) :
    (causticPosition time)⁻¹.transpose *
      (-(1 / 2 : ℝ) • causticSecondError epsilon) *
      (causticPosition time)⁻¹ = causticTidalError time epsilon := by
  have hInverse : (causticPosition time)⁻¹ =
      Matrix.diagonal ![1 / causticScale time, 1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [causticPosition, causticScale, Matrix.mul_apply,
        Fin.sum_univ_succ];
      field_simp
  rw [hInverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [causticSecondError, causticTidalError, causticScale,
      Matrix.mul_apply, Fin.sum_univ_succ];
    field_simp

/-- The plotted diagonal error attains the exact operator-norm bound. -/
theorem caustic_error_norm_eq_bound {time epsilon : ℝ}
    (h0 : 0 ≤ time) (h1 : time < 1) (hE : 0 ≤ epsilon) :
    ‖causticTidalError time epsilon‖ =
      ‖causticSecondError epsilon‖ /
        (2 * gramLeastEigenvalue (causticGram time)
          (caustic_gram_posDef h1)) := by
  have hScale : 0 < causticScale time := by
    dsimp [causticScale]
    linarith
  have hDen : 0 < 2 * (causticScale time) ^ 2 := by positivity
  have hValue : 0 ≤ epsilon / (2 * (causticScale time) ^ 2) := by
    positivity
  have hError : ‖causticSecondError epsilon‖ = epsilon := by
    rw [causticSecondError, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hE]
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg hE, hE]
    · have h := norm_le_pi_norm
        (![epsilon, (0 : ℝ), 0] : Fin 3 → ℝ) (0 : Fin 3)
      simpa [Real.norm_eq_abs, abs_of_nonneg hE] using h
  have hTide : ‖causticTidalError time epsilon‖ =
      epsilon / (2 * (causticScale time) ^ 2) := by
    rw [causticTidalError, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hValue]
      intro i
      fin_cases i <;>
        simp [Real.norm_eq_abs, abs_of_nonneg hE, hValue]
    · have h := norm_le_pi_norm
        (![-epsilon / (2 * (causticScale time) ^ 2),
            (0 : ℝ), 0] : Fin 3 → ℝ) (0 : Fin 3)
      simpa [Real.norm_eq_abs, abs_div, abs_of_nonneg hE,
        abs_of_pos hDen] using h
  rw [hTide, hError, caustic_least_gram_eigenvalue h0 h1]

/-- The nonzero diagonal value is the exact generalized tidal eigenvalue shift. -/
theorem caustic_tidal_error_spectrum (time epsilon : ℝ) :
    spectrum ℝ (causticTidalError time epsilon) =
      {-epsilon / (2 * (causticScale time) ^ 2), 0} := by
  rw [causticTidalError, spectrum_diagonal]
  ext value
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · subst value
      exact ⟨0, rfl⟩
    · subst value
      exact ⟨1, rfl⟩

end Continuance.TidalReconstruction
