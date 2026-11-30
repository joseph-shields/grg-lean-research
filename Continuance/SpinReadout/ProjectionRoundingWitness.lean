import Continuance.SpinReadout.ProjectionNormalization

/-!
# PUB05: an exact binary-rational numerical rounding witness

The source routine's recorded diagonal input/output are interpreted as exact
binary rationals. Its raw output is not exactly trace one, yet is within
10^-15 in Frobenius norm of the proved exact nearest physical matrix.
This is one source-bound numerical observation, not an unrestricted backend
correctness theorem.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

def sourceObservedInputValuesQ : Fin 4 → ℚ :=
  ![3602879701896397/36028797018963968,
    3602879701896397/18014398509481984,
    5404319552844595/18014398509481984,
    3602879701896397/9007199254740992]

def sourceObservedOutputValuesQ : Fin 4 → ℚ :=
  ![1801439850948199/18014398509481984,
    7205759403792795/36028797018963968,
    1351079888211149/4503599627370496,
    3602879701896397/9007199254740992]

def sourceFourRealDiagonal (v : Fin 4 → ℝ) : PairOperator :=
  sourceRealDiagonal (v ∘ sourceFourLabelEquiv.symm)

theorem source_four_real_diagonal_trace (v : Fin 4 → ℝ) :
    Matrix.trace (sourceFourRealDiagonal v) = (∑ i, (v i : ℂ)) := by
  unfold sourceFourRealDiagonal sourceRealDiagonal
  rw [Matrix.trace_diagonal, ← sourceFourLabelEquiv.sum_comp]
  simp

def sourceObservedInputMatrix : PairOperator :=
  sourceFourRealDiagonal (fun i => (sourceObservedInputValuesQ i : ℝ))

def sourceObservedOutputMatrix : PairOperator :=
  sourceFourRealDiagonal (fun i => (sourceObservedOutputValuesQ i : ℝ))

noncomputable def sourceObservedExactThreshold : ℝ := 1 / 144115188075855872

noncomputable def sourceObservedIdealProjection : PairOperator :=
  sourceFourRealDiagonal (fun i => (sourceObservedInputValuesQ i : ℝ) - sourceObservedExactThreshold)

theorem source_observed_output_trace :
    Matrix.trace sourceObservedOutputMatrix =
      (36028797018963973 / 36028797018963968 : ℂ) := by
  rw [sourceObservedOutputMatrix, source_four_real_diagonal_trace]
  norm_num [sourceObservedOutputValuesQ, Fin.sum_univ_succ]

theorem source_observed_output_not_trace_one :
    Matrix.trace sourceObservedOutputMatrix ≠ 1 := by
  rw [source_observed_output_trace]
  norm_num

theorem source_observed_ideal_physical :
    sourceObservedIdealProjection.PosSemidef ∧
      Matrix.trace sourceObservedIdealProjection = 1 := by
  constructor
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    apply Complex.nonneg_iff.mpr
    refine ⟨?_, by simp⟩
    have h (j : Fin 4) : 0 ≤ (sourceObservedInputValuesQ j : ℝ) - sourceObservedExactThreshold := by
      fin_cases j <;> norm_num [sourceObservedInputValuesQ, sourceObservedExactThreshold]
    exact h (sourceFourLabelEquiv.symm i)
  · rw [sourceObservedIdealProjection, source_four_real_diagonal_trace]
    norm_num [sourceObservedInputValuesQ, sourceObservedExactThreshold, Fin.sum_univ_succ]

theorem source_observed_input_minus_ideal :
    sourceObservedInputMatrix - sourceObservedIdealProjection =
      (sourceObservedExactThreshold : ℂ) • (1 : PairOperator) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [sourceObservedInputMatrix, sourceObservedIdealProjection, sourceFourRealDiagonal,
      sourceRealDiagonal]
  · simp [sourceObservedInputMatrix, sourceObservedIdealProjection, sourceFourRealDiagonal,
      sourceRealDiagonal, hij]

theorem source_observed_exact_slack_zero :
    sourceProjectionSlack sourceObservedInputMatrix sourceObservedIdealProjection
      sourceObservedExactThreshold = 0 := by
  rw [sourceProjectionSlack, source_observed_input_minus_ideal, sub_self]

theorem source_observed_exact_dual_gap_zero :
    sourceProjectionDualGap sourceObservedInputMatrix sourceObservedIdealProjection
      sourceObservedExactThreshold = 0 := by
  rw [sourceProjectionDualGap, source_observed_input_minus_ideal,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, source_observed_ideal_physical.2]
  simp

theorem source_observed_ideal_eq_exact_projection :
    sourceObservedIdealProjection = sourceComputedSpectralProjection sourceObservedInputMatrix
      (source_real_diagonal_hermitian _) := by
  obtain ⟨hp, htr⟩ := source_observed_ideal_physical
  have h := (source_projection_posterior_certificate sourceObservedInputMatrix sourceObservedIdealProjection
    (source_real_diagonal_hermitian _) hp htr sourceObservedExactThreshold
    (by rw [source_observed_exact_slack_zero]
        simpa using (Matrix.posSemidef_conjTranspose_mul_self (0 : PairOperator)))).2.2
  rw [source_observed_exact_dual_gap_zero] at h
  simp only [mul_zero, Real.sqrt_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem source_observed_rounding_distance_sq :
    ‖sourceObservedOutputMatrix - sourceObservedIdealProjection‖ ^ 2 =
      (33 / 5192296858534827628530496329220096 : ℝ) := by
  rw [sourceObservedOutputMatrix, sourceObservedIdealProjection, sourceFourRealDiagonal,
    sourceFourRealDiagonal, source_real_diagonal_distance_sq,
    ← sourceFourLabelEquiv.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  norm_num [sourceObservedInputValuesQ, sourceObservedOutputValuesQ,
    sourceObservedExactThreshold, Fin.sum_univ_succ]

theorem source_observed_rounding_distance_bound :
    ‖sourceObservedOutputMatrix - sourceComputedSpectralProjection sourceObservedInputMatrix
      (source_real_diagonal_hermitian _)‖ < (1 / 1000000000000000 : ℝ) := by
  rw [← source_observed_ideal_eq_exact_projection]
  have hs := source_observed_rounding_distance_sq
  have hn := norm_nonneg (sourceObservedOutputMatrix - sourceObservedIdealProjection)
  nlinarith

end Continuance.SpinReadout
