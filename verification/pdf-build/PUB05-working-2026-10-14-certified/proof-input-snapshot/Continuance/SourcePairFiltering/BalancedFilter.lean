import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Balanced fixed-marginal sector filters for PUB04 Theorem 3.1

The projector entry bound and positivity of the two preparations are
proved directly from self-adjoint idempotence and constant diagonal.
-/

namespace Continuance.SourcePairFiltering

variable {label : Type*} [Fintype label] [DecidableEq label]

omit [DecidableEq label] in
/-- Every symmetric idempotent real matrix is positive semidefinite. -/
theorem symmetric_projector_posSemidef
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (idempotent : projector * projector = projector) :
    projector.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self projector
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, symmetric, idempotent] using h

/-- Equal projector diagonals bound every entry in absolute value.
Two-coordinate quadratic tests give this without a separate matrix
Cauchy-Schwarz theorem. -/
theorem symmetric_projector_entry_abs_le_diagonal
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (idempotent : projector * projector = projector)
    (diagonal : ℝ) (diagonal_constant : ∀ i, projector i i = diagonal)
    (i j : label) :
    |projector i j| ≤ diagonal := by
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
  rw [diagonal_constant i, diagonal_constant j, transpose_entry] at plus minus
  rw [abs_le]
  constructor <;> linarith

/-- The source's plus preparation, with c=d/N its common diagonal. -/
noncomputable def balancedPlus (projector : Matrix label label ℝ)
    (diagonal : ℝ) (i j : label) : ℝ :=
  let count := (Fintype.card label : ℝ)
  1 / count ^ 2 + projector i j / (count ^ 2 * diagonal)

/-- The source's minus preparation. -/
noncomputable def balancedMinus (projector : Matrix label label ℝ)
    (diagonal : ℝ) (i j : label) : ℝ :=
  let count := (Fintype.card label : ℝ)
  1 / count ^ 2 - projector i j / (count ^ 2 * diagonal)

/-- Both constructed preparation entries are nonnegative. -/
theorem balanced_preparations_nonnegative [Nonempty label]
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (idempotent : projector * projector = projector)
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (diagonal_constant : ∀ i, projector i i = diagonal)
    (i j : label) :
    0 ≤ balancedPlus projector diagonal i j ∧
    0 ≤ balancedMinus projector diagonal i j := by
  let count := (Fintype.card label : ℝ)
  have count_positive : 0 < count := by
    dsimp [count]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have denominator_positive : 0 < count ^ 2 * diagonal := by positivity
  have entry_bound := symmetric_projector_entry_abs_le_diagonal
    projector symmetric idempotent diagonal diagonal_constant i j
  have lower := (abs_le.mp entry_bound).1
  have upper := (abs_le.mp entry_bound).2
  constructor
  · have formula : balancedPlus projector diagonal i j =
        (diagonal + projector i j) / (count ^ 2 * diagonal) := by
      unfold balancedPlus
      dsimp [count]
      field_simp
    rw [formula]
    exact div_nonneg (by linarith) (le_of_lt denominator_positive)
  · have formula : balancedMinus projector diagonal i j =
        (diagonal - projector i j) / (count ^ 2 * diagonal) := by
      unfold balancedMinus
      dsimp [count]
      field_simp
    rw [formula]
    exact div_nonneg (by linarith) (le_of_lt denominator_positive)

omit [DecidableEq label] in
/-- The zero row sums of a nonconstant spectral projector make both
preparations uniform on the first source label. -/
theorem balanced_preparations_row_marginals [Nonempty label]
    (projector : Matrix label label ℝ)
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (row_zero : ∀ i, ∑ j, projector i j = 0) (i : label) :
    (∑ j, balancedPlus projector diagonal i j) =
        1 / (Fintype.card label : ℝ) ∧
      (∑ j, balancedMinus projector diagonal i j) =
        1 / (Fintype.card label : ℝ) := by
  let count := (Fintype.card label : ℝ)
  have count_positive : 0 < count := by
    dsimp [count]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : count ≠ 0 := ne_of_gt count_positive
  have diagonal_ne : diagonal ≠ 0 := ne_of_gt diagonal_positive
  have plus_sum : (∑ j, balancedPlus projector diagonal i j) =
      count / count ^ 2 + (∑ j, projector i j) / (count ^ 2 * diagonal) := by
    simp [balancedPlus, Finset.sum_add_distrib, count, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have minus_sum : (∑ j, balancedMinus projector diagonal i j) =
      count / count ^ 2 - (∑ j, projector i j) / (count ^ 2 * diagonal) := by
    simp [balancedMinus, Finset.sum_sub_distrib, count, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [plus_sum, minus_sum, row_zero i]
  dsimp [count] at count_ne ⊢
  field_simp [count_ne, diagonal_ne]
  constructor <;> ring

omit [DecidableEq label] in
/-- Symmetry supplies the same uniform marginal on the second label. -/
theorem balanced_preparations_column_marginals [Nonempty label]
    (projector : Matrix label label ℝ)
    (symmetric : projector.transpose = projector)
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (row_zero : ∀ i, ∑ j, projector i j = 0) (j : label) :
    (∑ i, balancedPlus projector diagonal i j) =
        1 / (Fintype.card label : ℝ) ∧
      (∑ i, balancedMinus projector diagonal i j) =
        1 / (Fintype.card label : ℝ) := by
  have transpose_entry (i j : label) : projector i j = projector j i := by
    have h := congrArg (fun matrix : Matrix label label ℝ => matrix i j) symmetric
    simpa using h.symm
  have plus_equal : (∑ i, balancedPlus projector diagonal i j) =
      ∑ i, balancedPlus projector diagonal j i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [balancedPlus, transpose_entry i j]
  have minus_equal : (∑ i, balancedMinus projector diagonal i j) =
      ∑ i, balancedMinus projector diagonal j i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [balancedMinus, transpose_entry i j]
  rw [plus_equal, minus_equal]
  exact balanced_preparations_row_marginals projector diagonal
    diagonal_positive row_zero j

omit [DecidableEq label] in
/-- The two row marginals also give total probability one. -/
theorem balanced_preparations_normalized [Nonempty label]
    (projector : Matrix label label ℝ)
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (row_zero : ∀ i, ∑ j, projector i j = 0) :
    (∑ i, ∑ j, balancedPlus projector diagonal i j) = 1 ∧
      (∑ i, ∑ j, balancedMinus projector diagonal i j) = 1 := by
  let count := (Fintype.card label : ℝ)
  have count_positive : 0 < count := by
    dsimp [count]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : count ≠ 0 := ne_of_gt count_positive
  constructor
  · calc
      (∑ i, ∑ j, balancedPlus projector diagonal i j) =
          ∑ _i : label, 1 / count := by
            apply Finset.sum_congr rfl
            intro i _
            exact (balanced_preparations_row_marginals projector diagonal
              diagonal_positive row_zero i).1
      _ = 1 := by simp [count]
  · calc
      (∑ i, ∑ j, balancedMinus projector diagonal i j) =
          ∑ _i : label, 1 / count := by
            apply Finset.sum_congr rfl
            intro i _
            exact (balanced_preparations_row_marginals projector diagonal
              diagonal_positive row_zero i).2
      _ = 1 := by simp [count]

/-- Enlarging the symmetric projector perturbation past coefficient one
makes a diagonal probability negative. -/
noncomputable def balancedMinusWithCoefficient
    (projector : Matrix label label ℝ)
    (diagonal coefficient : ℝ) (i j : label) : ℝ :=
  let count := (Fintype.card label : ℝ)
  1 / count ^ 2 - coefficient * projector i j /
    (count ^ 2 * diagonal)

omit [DecidableEq label] in
theorem balanced_symmetric_coefficient_le_one [Nonempty label]
    (projector : Matrix label label ℝ)
    (diagonal coefficient : ℝ) (diagonal_positive : 0 < diagonal)
    (diagonal_constant : ∀ i, projector i i = diagonal)
    (minus_nonnegative : ∀ i j,
      0 ≤ balancedMinusWithCoefficient projector diagonal coefficient i j) :
    coefficient ≤ 1 := by
  let i : label := Classical.choice inferInstance
  let count := (Fintype.card label : ℝ)
  have count_positive : 0 < count := by
    dsimp [count]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have diagonal_test := minus_nonnegative i i
  rw [show balancedMinusWithCoefficient projector diagonal coefficient i i =
      (1 - coefficient) / count ^ 2 by
    unfold balancedMinusWithCoefficient
    rw [diagonal_constant i]
    dsimp [count]
    field_simp] at diagonal_test
  have one_minus_nonnegative : 0 ≤ 1 - coefficient := by
    rcases div_nonneg_iff.mp diagonal_test with h | h
    · exact h.1
    · nlinarith [sq_pos_of_pos count_positive]
  linarith

/-- Normalized mean response of the plus preparation to a coefficient
kernel K; the physical common factor is handled outside this definition. -/
noncomputable def balancedMeanPlus
    (kernel projector : Matrix label label ℝ) (diagonal : ℝ) : ℝ :=
  ∑ i, ∑ j, balancedPlus projector diagonal i j *
    (Fintype.card label : ℝ) * kernel i j

noncomputable def balancedMeanMinus
    (kernel projector : Matrix label label ℝ) (diagonal : ℝ) : ℝ :=
  ∑ i, ∑ j, balancedMinus projector diagonal i j *
    (Fintype.card label : ℝ) * kernel i j

omit [DecidableEq label] in
/-- The two means split into the uniform kernel average and the
projector-kernel pairing. -/
theorem balanced_mean_pairing_formulas [Nonempty label]
    (kernel projector : Matrix label label ℝ)
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal) :
    balancedMeanPlus kernel projector diagonal =
      (∑ i, ∑ j, kernel i j) / (Fintype.card label : ℝ) +
      (∑ i, ∑ j, projector i j * kernel i j) /
        ((Fintype.card label : ℝ) * diagonal) ∧
    balancedMeanMinus kernel projector diagonal =
      (∑ i, ∑ j, kernel i j) / (Fintype.card label : ℝ) -
      (∑ i, ∑ j, projector i j * kernel i j) /
        ((Fintype.card label : ℝ) * diagonal) := by
  let count := (Fintype.card label : ℝ)
  have count_positive : 0 < count := by
    dsimp [count]
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : count ≠ 0 := ne_of_gt count_positive
  have diagonal_ne : diagonal ≠ 0 := ne_of_gt diagonal_positive
  have plus_entry (i j : label) :
      balancedPlus projector diagonal i j * count * kernel i j =
        kernel i j / count + projector i j * kernel i j / (count * diagonal) := by
    unfold balancedPlus
    dsimp [count]
    field_simp
  have minus_entry (i j : label) :
      balancedMinus projector diagonal i j * count * kernel i j =
        kernel i j / count - projector i j * kernel i j / (count * diagonal) := by
    unfold balancedMinus
    dsimp [count]
    field_simp
  constructor
  · unfold balancedMeanPlus
    conv_lhs =>
      enter [2, i, 2, j]
      rw [plus_entry i j]
    simp [Finset.sum_add_distrib, ← Finset.sum_div, count]
  · unfold balancedMeanMinus
    conv_lhs =>
      enter [2, i, 2, j]
      rw [minus_entry i j]
    simp [Finset.sum_sub_distrib, ← Finset.sum_div, count]

omit [DecidableEq label] in
/-- The response-isolation algebra, with the two projector pairings
left explicit until the complete spectral decomposition is checked. -/
theorem balanced_means_of_projector_pairings [Nonempty label]
    (kernel projector : Matrix label label ℝ)
    (diagonal common sector : ℝ) (diagonal_positive : 0 < diagonal)
    (uniform_pairing :
      (∑ i, ∑ j, kernel i j) / (Fintype.card label : ℝ) = common)
    (target_pairing :
      (∑ i, ∑ j, projector i j * kernel i j) /
        ((Fintype.card label : ℝ) * diagonal) = sector) :
    balancedMeanPlus kernel projector diagonal = common + sector ∧
    balancedMeanMinus kernel projector diagonal = common - sector ∧
    (balancedMeanPlus kernel projector diagonal -
        balancedMeanMinus kernel projector diagonal) / 2 = sector := by
  obtain ⟨plus_formula, minus_formula⟩ :=
    balanced_mean_pairing_formulas kernel projector diagonal diagonal_positive
  rw [uniform_pairing, target_pairing] at plus_formula minus_formula
  refine ⟨plus_formula, minus_formula, ?_⟩
  rw [plus_formula, minus_formula]
  ring

omit [DecidableEq label] in
/-- Entrywise pairing with a symmetric matrix is a matrix-product trace. -/
theorem entrywise_pairing_eq_trace_mul
    (left right : Matrix label label ℝ)
    (right_symmetric : right.transpose = right) :
    (∑ i, ∑ j, left i j * right i j) = (left * right).trace := by
  have entry (i j : label) : right j i = right i j := by
    have h := congrArg (fun matrix : Matrix label label ℝ => matrix j i)
      right_symmetric
    simpa using h.symm
  simp [Matrix.trace, Matrix.mul_apply, entry]

omit [DecidableEq label] in
/-- Orthogonal spectral projectors have zero entrywise pairing except
for their own rank, which is the trace of the selected projector. -/
theorem spectral_projector_entrywise_pairing
    {sector : Type*} [DecidableEq sector]
    (projectors : sector → Matrix label label ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (selected other : sector) :
    (∑ i, ∑ j, (projectors selected) i j * (projectors other) i j) =
      if selected = other then (projectors selected).trace else 0 := by
  rw [entrywise_pairing_eq_trace_mul _ _ (symmetric other),
    orthogonal selected other]
  split_ifs <;> simp

/-- A finite coefficient kernel in the graph's spectral projector basis. -/
noncomputable def spectralKernel
    {sector : Type*} [Fintype sector]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ) : Matrix label label ℝ :=
  ∑ s, coefficients s • projectors s

omit [Fintype label] [DecidableEq label] in
theorem spectral_kernel_symmetric
    {sector : Type*} [Fintype sector]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s) :
    (spectralKernel projectors coefficients).transpose =
      spectralKernel projectors coefficients := by
  simp [spectralKernel, Matrix.transpose_sum, Matrix.transpose_smul, symmetric]

theorem spectral_kernel_target_pairing
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (selected : sector) :
    (∑ i, ∑ j, (projectors selected) i j *
      (spectralKernel projectors coefficients) i j) =
        coefficients selected * (projectors selected).trace := by
  rw [entrywise_pairing_eq_trace_mul _ _
    (spectral_kernel_symmetric projectors coefficients symmetric)]
  simp [spectralKernel, Matrix.mul_sum, Matrix.trace_smul,
    orthogonal selected]

/-- A constant diagonal c makes the selected projector trace N c,
so its normalized kernel pairing is exactly the selected coefficient. -/
theorem spectral_kernel_target_normalized_pairing
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (selected : sector) (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (diagonal_constant : ∀ i, (projectors selected) i i = diagonal) :
    (∑ i, ∑ j, (projectors selected) i j *
      (spectralKernel projectors coefficients) i j) /
        ((Fintype.card label : ℝ) * diagonal) = coefficients selected := by
  rw [spectral_kernel_target_pairing projectors coefficients
    symmetric orthogonal selected]
  have trace_value : (projectors selected).trace =
      (Fintype.card label : ℝ) * diagonal := by
    simp [Matrix.trace, diagonal_constant]
  rw [trace_value]
  have count_positive : 0 < (Fintype.card label : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have denominator_ne : (Fintype.card label : ℝ) * diagonal ≠ 0 :=
    ne_of_gt (mul_pos count_positive diagonal_positive)
  field_simp [denominator_ne]

omit [DecidableEq label] in
/-- Orthogonality to the constant projector forces every other
projector to annihilate the all-ones vector. -/
theorem nonzero_projector_row_sum_zero
    {sector : Type*} [DecidableEq sector] [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector other : sector) (different : other ≠ zero_sector)
    (zero_entries : ∀ i j,
      (projectors zero_sector) i j = 1 / (Fintype.card label : ℝ))
    (i : label) :
    ∑ j, (projectors other) i j = 0 := by
  let j : label := Classical.choice inferInstance
  have count_positive : 0 < (Fintype.card label : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : (Fintype.card label : ℝ) ≠ 0 := ne_of_gt count_positive
  have product_zero : projectors other * projectors zero_sector = 0 := by
    simpa [different] using orthogonal other zero_sector
  have entry := congrArg (fun matrix : Matrix label label ℝ => matrix i j)
    product_zero
  simp only [Matrix.mul_apply, zero_entries, Matrix.zero_apply] at entry
  simp only [← Finset.sum_mul] at entry
  have factor_nonzero : 1 / (Fintype.card label : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp entry).resolve_right factor_nonzero

omit [DecidableEq label] in
/-- The constant sector is the only one with nonzero row sum in the
spectral kernel; its row sum equals its coefficient. -/
theorem spectral_kernel_row_sum
    {sector : Type*} [Fintype sector] [DecidableEq sector] [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector : sector)
    (zero_entries : ∀ i j,
      (projectors zero_sector) i j = 1 / (Fintype.card label : ℝ))
    (i : label) :
    (∑ j, (spectralKernel projectors coefficients) i j) =
      coefficients zero_sector := by
  have count_positive : 0 < (Fintype.card label : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : (Fintype.card label : ℝ) ≠ 0 := ne_of_gt count_positive
  have projector_row (s : sector) :
      (∑ j, (projectors s) i j) = if s = zero_sector then 1 else 0 := by
    by_cases same : s = zero_sector
    · subst s
      simp [zero_entries, count_ne]
    · simp [same, nonzero_projector_row_sum_zero projectors
        orthogonal zero_sector s same zero_entries i]
  calc
    (∑ j, (spectralKernel projectors coefficients) i j) =
        ∑ j, ∑ s, coefficients s * (projectors s) i j := by
      simp [spectralKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = ∑ s, ∑ j, coefficients s * (projectors s) i j :=
      Finset.sum_comm
    _ = ∑ s, coefficients s * (∑ j, (projectors s) i j) := by
      simp [Finset.mul_sum]
    _ = ∑ s, if s = zero_sector then coefficients s else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [projector_row s]
      split_ifs <;> ring
    _ = coefficients zero_sector := by simp

omit [DecidableEq label] in
/-- The uniform preparation pairs the kernel only with its constant
spectral coefficient. -/
theorem spectral_kernel_uniform_normalized_pairing
    {sector : Type*} [Fintype sector] [DecidableEq sector] [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector : sector)
    (zero_entries : ∀ i j,
      (projectors zero_sector) i j = 1 / (Fintype.card label : ℝ)) :
    (∑ i, ∑ j, (spectralKernel projectors coefficients) i j) /
      (Fintype.card label : ℝ) = coefficients zero_sector := by
  have count_positive : 0 < (Fintype.card label : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have count_ne : (Fintype.card label : ℝ) ≠ 0 := ne_of_gt count_positive
  simp_rw [spectral_kernel_row_sum projectors coefficients
    orthogonal zero_sector zero_entries]
  simp [count_ne]

omit [DecidableEq label] in
/-- The diagonal normalization c equals trace(P)/N, so the preparation
definitions match the manuscript's d=trace(P) formula exactly. -/
theorem balanced_plus_source_formula [Nonempty label]
    (projector : Matrix label label ℝ)
    (diagonal : ℝ)
    (diagonal_constant : ∀ i, projector i i = diagonal)
    (i j : label) :
    balancedPlus projector diagonal i j =
      1 / (Fintype.card label : ℝ) ^ 2 +
        projector i j /
          ((Fintype.card label : ℝ) * projector.trace) := by
  have trace_value : projector.trace =
      (Fintype.card label : ℝ) * diagonal := by
    simp [Matrix.trace, diagonal_constant]
  rw [trace_value]
  unfold balancedPlus
  ring

omit [DecidableEq label] in
theorem balanced_minus_source_formula [Nonempty label]
    (projector : Matrix label label ℝ)
    (diagonal : ℝ)
    (diagonal_constant : ∀ i, projector i i = diagonal)
    (i j : label) :
    balancedMinus projector diagonal i j =
      1 / (Fintype.card label : ℝ) ^ 2 -
        projector i j /
          ((Fintype.card label : ℝ) * projector.trace) := by
  have trace_value : projector.trace =
      (Fintype.card label : ℝ) * diagonal := by
    simp [Matrix.trace, diagonal_constant]
  rw [trace_value]
  unfold balancedMinus
  ring

/-- PUB04 Theorem 3.1: balanced fixed-marginal preparations isolate
one spectral sector and attain the largest symmetric coefficient. -/
theorem balanced_fixed_marginal_sector_filter
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (coefficients : sector → ℝ)
    (symmetric : ∀ s, (projectors s).transpose = projectors s)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector selected : sector) (selected_nonzero : selected ≠ zero_sector)
    (zero_entries : ∀ i j,
      (projectors zero_sector) i j = 1 / (Fintype.card label : ℝ))
    (diagonal : ℝ) (diagonal_positive : 0 < diagonal)
    (diagonal_constant : ∀ i, (projectors selected) i i = diagonal) :
    (∀ i j, 0 ≤ balancedPlus (projectors selected) diagonal i j ∧
      0 ≤ balancedMinus (projectors selected) diagonal i j) ∧
    (∀ i, (∑ j, balancedPlus (projectors selected) diagonal i j) =
        1 / (Fintype.card label : ℝ) ∧
      (∑ j, balancedMinus (projectors selected) diagonal i j) =
        1 / (Fintype.card label : ℝ)) ∧
    (∀ j, (∑ i, balancedPlus (projectors selected) diagonal i j) =
        1 / (Fintype.card label : ℝ) ∧
      (∑ i, balancedMinus (projectors selected) diagonal i j) =
        1 / (Fintype.card label : ℝ)) ∧
    ((∑ i, ∑ j, balancedPlus (projectors selected) diagonal i j) = 1 ∧
      (∑ i, ∑ j, balancedMinus (projectors selected) diagonal i j) = 1) ∧
    (balancedMeanPlus (spectralKernel projectors coefficients)
        (projectors selected) diagonal =
          coefficients zero_sector + coefficients selected ∧
      balancedMeanMinus (spectralKernel projectors coefficients)
        (projectors selected) diagonal =
          coefficients zero_sector - coefficients selected ∧
      (balancedMeanPlus (spectralKernel projectors coefficients)
          (projectors selected) diagonal -
        balancedMeanMinus (spectralKernel projectors coefficients)
          (projectors selected) diagonal) / 2 = coefficients selected) ∧
    (∀ coefficient : ℝ,
      (∀ i j, 0 ≤ balancedMinusWithCoefficient (projectors selected)
        diagonal coefficient i j) → coefficient ≤ 1) := by
  have idempotent : projectors selected * projectors selected =
      projectors selected := by simpa using orthogonal selected selected
  have row_zero (i : label) : ∑ j, (projectors selected) i j = 0 :=
    nonzero_projector_row_sum_zero projectors orthogonal
      zero_sector selected selected_nonzero zero_entries i
  have uniform_pairing := spectral_kernel_uniform_normalized_pairing
    projectors coefficients orthogonal zero_sector zero_entries
  have target_pairing := spectral_kernel_target_normalized_pairing
    projectors coefficients symmetric orthogonal selected diagonal
      diagonal_positive diagonal_constant
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact balanced_preparations_nonnegative (projectors selected)
      (symmetric selected) idempotent diagonal diagonal_positive
      diagonal_constant i j
  · intro i
    exact balanced_preparations_row_marginals (projectors selected)
      diagonal diagonal_positive row_zero i
  · intro j
    exact balanced_preparations_column_marginals (projectors selected)
      (symmetric selected) diagonal diagonal_positive row_zero j
  · exact balanced_preparations_normalized (projectors selected)
      diagonal diagonal_positive row_zero
  · exact balanced_means_of_projector_pairings
      (spectralKernel projectors coefficients) (projectors selected)
      diagonal (coefficients zero_sector) (coefficients selected)
      diagonal_positive uniform_pairing target_pairing
  · intro coefficient feasible
    exact balanced_symmetric_coefficient_le_one (projectors selected)
      diagonal coefficient diagonal_positive diagonal_constant feasible

end Continuance.SourcePairFiltering
