import Continuance.SourcePairFiltering.BalancedFilter

/-!
# PUB04 unnumbered general projector filter

For a symmetric idempotent projector with zero constant-vector response,
the maximal diagonal bounds every entry. This verifies feasibility of
the source's `N⁻² ± ε P/N` preparations without a constant-diagonal
assumption, and their spectral contrast coefficient.
-/

namespace Continuance.SourcePairFiltering
variable {label : Type*} [Fintype label] [DecidableEq label]

theorem symmetric_projector_entry_abs_le_max_diagonal
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (idempotent : projector * projector = projector)
    (m : ℝ) (diagonal_le : ∀ i, projector i i ≤ m)
    (i j : label) : |projector i j| ≤ m := by
  have psd := symmetric_projector_posSemidef projector symmetric idempotent
  have plus := psd.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have minus := psd.dotProduct_mulVec_nonneg
    (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  simp only [star_trivial] at plus minus
  simp [dotProduct_add, dotProduct_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_single] at plus minus
  have transpose_entry : projector j i = projector i j := by
    have h := congrArg (fun matrix : Matrix label label ℝ => matrix j i) symmetric
    simpa using h.symm
  rw [transpose_entry] at plus minus
  rw [abs_le]
  constructor <;> linarith [diagonal_le i, diagonal_le j]

omit [DecidableEq label] in
theorem projector_row_zero_of_ones_zero
    (projector : Matrix label label ℝ)
    (h : projector.mulVec (fun _ => (1 : ℝ)) = 0) :
    ∀ i, ∑ j, projector i j = 0 := by
  intro i
  have hi := congrArg (fun v : label → ℝ => v i) h
  simpa [Matrix.mulVec, dotProduct] using hi

noncomputable def generalProjectorPlus (projector : Matrix label label ℝ)
    (ε : ℝ) (i j : label) : ℝ :=
  1 / (Fintype.card label : ℝ) ^ 2 + ε * projector i j / (Fintype.card label : ℝ)
noncomputable def generalProjectorMinus (projector : Matrix label label ℝ)
    (ε : ℝ) (i j : label) : ℝ :=
  1 / (Fintype.card label : ℝ) ^ 2 - ε * projector i j / (Fintype.card label : ℝ)

theorem general_projector_preparations_nonnegative [Nonempty label]
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (idempotent : projector * projector = projector)
    (m ε : ℝ) (hm : 0 < m) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / ((Fintype.card label : ℝ) * m))
    (diagonal_le : ∀ i, projector i i ≤ m)
    (i j : label) :
    0 ≤ generalProjectorPlus projector ε i j ∧
      0 ≤ generalProjectorMinus projector ε i j := by
  let n : ℝ := Fintype.card label
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hnm : n * m ≠ 0 := ne_of_gt (mul_pos hn hm)
  have hεm : ε * m ≤ 1 / n := by
    have hε' : ε ≤ 1 / (n * m) := hε
    have h := mul_le_mul_of_nonneg_right hε' (le_of_lt hm)
    have heq : 1 / (n * m) * m = 1 / n := by
      field_simp
    rw [heq] at h
    exact h
  have hentry := symmetric_projector_entry_abs_le_max_diagonal
    projector symmetric idempotent m diagonal_le i j
  have hδ : |ε * projector i j| ≤ 1 / n := by
    calc
      |ε * projector i j| = ε * |projector i j| := by
        rw [abs_mul, abs_of_nonneg hε0]
      _ ≤ ε * m := mul_le_mul_of_nonneg_left hentry hε0
      _ ≤ 1 / n := hεm
  have hq : 0 < 1 / n := one_div_pos.mpr hn
  have hδ' := (abs_le.mp hδ)
  constructor
  · unfold generalProjectorPlus
    change 0 ≤ 1 / n ^ 2 + ε * projector i j / n
    have h := mul_nonneg (show 0 ≤ 1 / n by positivity)
      (show 0 ≤ 1 / n + ε * projector i j by linarith [hδ'.1])
    convert h using 1; field_simp
  · unfold generalProjectorMinus
    change 0 ≤ 1 / n ^ 2 - ε * projector i j / n
    have h := mul_nonneg (show 0 ≤ 1 / n by positivity)
      (show 0 ≤ 1 / n - ε * projector i j by linarith [hδ'.2])
    convert h using 1; field_simp

omit [DecidableEq label] in
theorem general_projector_row_marginals [Nonempty label]
    (projector : Matrix label label ℝ) (ε : ℝ)
    (row_zero : ∀ i, ∑ j, projector i j = 0) (i : label) :
    (∑ j, generalProjectorPlus projector ε i j) =
      1 / (Fintype.card label : ℝ) ∧
    (∑ j, generalProjectorMinus projector ε i j) =
      1 / (Fintype.card label : ℝ) := by
  let n : ℝ := Fintype.card label
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (ne_of_gt (Fintype.card_pos_iff.mpr inferInstance))
  have hs : (∑ j, ε * projector i j / n) = 0 := by
    calc
      (∑ j, ε * projector i j / n) = ε / n * ∑ j, projector i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [row_zero i]; ring
  have hc : (∑ _j : label, (1 : ℝ) / n ^ 2) = 1 / n := by
    simp [n]
    field_simp
  constructor
  · change (∑ j : label, (1 / n ^ 2 + ε * projector i j / n)) = 1 / n
    rw [Finset.sum_add_distrib, hc, hs, add_zero]
  · change (∑ j : label, (1 / n ^ 2 - ε * projector i j / n)) = 1 / n
    rw [Finset.sum_sub_distrib, hc, hs, sub_zero]

omit [DecidableEq label] in
theorem general_projector_column_marginals [Nonempty label]
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector) (ε : ℝ)
    (row_zero : ∀ i, ∑ j, projector i j = 0) (j : label) :
    (∑ i, generalProjectorPlus projector ε i j) =
      1 / (Fintype.card label : ℝ) ∧
    (∑ i, generalProjectorMinus projector ε i j) =
      1 / (Fintype.card label : ℝ) := by
  have hentry (i : label) : projector i j = projector j i := by
    have h := congrArg (fun A : Matrix label label ℝ => A i j) symmetric
    simpa using h.symm
  have hp : (∑ i, generalProjectorPlus projector ε i j) =
      ∑ i, generalProjectorPlus projector ε j i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [generalProjectorPlus, hentry i]
  have hm : (∑ i, generalProjectorMinus projector ε i j) =
      ∑ i, generalProjectorMinus projector ε j i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [generalProjectorMinus, hentry i]
  rw [hp, hm]
  exact general_projector_row_marginals projector ε row_zero j

omit [DecidableEq label] in
theorem general_projector_preparations_normalized [Nonempty label]
    (projector : Matrix label label ℝ) (ε : ℝ)
    (row_zero : ∀ i, ∑ j, projector i j = 0) :
    (∑ i, ∑ j, generalProjectorPlus projector ε i j) = 1 ∧
    (∑ i, ∑ j, generalProjectorMinus projector ε i j) = 1 := by
  let n : ℝ := Fintype.card label
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast (ne_of_gt (Fintype.card_pos_iff.mpr inferInstance))
  constructor
  · calc
      (∑ i, ∑ j, generalProjectorPlus projector ε i j) =
          ∑ _i : label, 1 / n := by
        apply Finset.sum_congr rfl
        intro i _
        exact (general_projector_row_marginals projector ε row_zero i).1
      _ = 1 := by simp [n]
  · calc
      (∑ i, ∑ j, generalProjectorMinus projector ε i j) =
          ∑ _i : label, 1 / n := by
        apply Finset.sum_congr rfl
        intro i _
        exact (general_projector_row_marginals projector ε row_zero i).2
      _ = 1 := by simp [n]

noncomputable def generalProjectorMeanPlus
    (kernel projector : Matrix label label ℝ) (ε : ℝ) : ℝ :=
  ∑ i, ∑ j, generalProjectorPlus projector ε i j *
    (Fintype.card label : ℝ) * kernel i j
noncomputable def generalProjectorMeanMinus
    (kernel projector : Matrix label label ℝ) (ε : ℝ) : ℝ :=
  ∑ i, ∑ j, generalProjectorMinus projector ε i j *
    (Fintype.card label : ℝ) * kernel i j

omit [DecidableEq label] in
theorem general_projector_mean_difference [Nonempty label]
    (kernel projector : Matrix label label ℝ) (ε : ℝ) :
    generalProjectorMeanPlus kernel projector ε -
      generalProjectorMeanMinus kernel projector ε =
      2 * ε * ∑ i, ∑ j, projector i j * kernel i j := by
  unfold generalProjectorMeanPlus generalProjectorMeanMinus
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hn : (Fintype.card label : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos_iff.mpr inferInstance))
  have h (i j : label) :
      (generalProjectorPlus projector ε i j * (Fintype.card label : ℝ) * kernel i j -
        generalProjectorMinus projector ε i j * (Fintype.card label : ℝ) * kernel i j) =
        2 * ε * projector i j * kernel i j := by
    unfold generalProjectorPlus generalProjectorMinus
    field_simp
    ring
  simp_rw [h]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem general_projector_spectral_response [Nonempty label]
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (selected : sector) (ε : ℝ) :
    generalProjectorMeanPlus (spectralKernel projectors coefficients)
      (projectors selected) ε -
    generalProjectorMeanMinus (spectralKernel projectors coefficients)
      (projectors selected) ε =
      2 * ε * (projectors selected).trace * coefficients selected := by
  rw [general_projector_mean_difference,
    spectral_kernel_target_pairing projectors coefficients symmetric orthogonal selected]
  ring
end Continuance.SourcePairFiltering
