import Continuance.SpinReadout.ProjectionNormalization

/-!
# Exact rational real/imaginary matrix certificates

Arithmetic identities are checked over rational matrices, then transported
to the actual complex two-spin operators by the proved embedding.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

abbrev SourceRatMatrix := Matrix PairIndex PairIndex ℚ

noncomputable def sourceRatMatrixCast (R : SourceRatMatrix) : PairOperator := R.map (Rat.castHom ℂ)

noncomputable def sourceRatComplexMatrix (R S : SourceRatMatrix) : PairOperator :=
  sourceRatMatrixCast R + Complex.I • sourceRatMatrixCast S

theorem source_rat_matrix_cast_add (R S : SourceRatMatrix) :
    sourceRatMatrixCast (R + S) = sourceRatMatrixCast R + sourceRatMatrixCast S := by
  ext i j
  simp [sourceRatMatrixCast]

theorem source_rat_matrix_cast_sub (R S : SourceRatMatrix) :
    sourceRatMatrixCast (R - S) = sourceRatMatrixCast R - sourceRatMatrixCast S := by
  ext i j
  simp [sourceRatMatrixCast]

theorem source_rat_matrix_cast_mul (R S : SourceRatMatrix) :
    sourceRatMatrixCast (R * S) = sourceRatMatrixCast R * sourceRatMatrixCast S := by
  unfold sourceRatMatrixCast
  exact Matrix.map_mul

theorem source_rat_complex_matrix_add (R S T V : SourceRatMatrix) :
    sourceRatComplexMatrix (R + T) (S + V) =
      sourceRatComplexMatrix R S + sourceRatComplexMatrix T V := by
  simp only [sourceRatComplexMatrix, source_rat_matrix_cast_add, smul_add]
  abel

theorem source_rat_complex_matrix_sub (R S T V : SourceRatMatrix) :
    sourceRatComplexMatrix (R - T) (S - V) =
      sourceRatComplexMatrix R S - sourceRatComplexMatrix T V := by
  simp only [sourceRatComplexMatrix, source_rat_matrix_cast_sub, smul_sub]
  abel

theorem source_rat_complex_matrix_mul (R S T V : SourceRatMatrix) :
    sourceRatComplexMatrix R S * sourceRatComplexMatrix T V =
      sourceRatComplexMatrix (R * T - S * V) (R * V + S * T) := by
  simp only [sourceRatComplexMatrix, source_rat_matrix_cast_add,
    source_rat_matrix_cast_sub, source_rat_matrix_cast_mul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
  abel

theorem source_rat_complex_matrix_conjTranspose (R S : SourceRatMatrix) :
    (sourceRatComplexMatrix R S).conjTranspose =
      sourceRatComplexMatrix R.transpose (-S.transpose) := by
  ext i j
  simp [sourceRatComplexMatrix, sourceRatMatrixCast, Matrix.conjTranspose_apply,
    Matrix.transpose_apply]

theorem source_rat_complex_matrix_trace (R S : SourceRatMatrix) :
    Matrix.trace (sourceRatComplexMatrix R S) =
      ((Matrix.trace R : ℚ) : ℂ) + Complex.I * ((Matrix.trace S : ℚ) : ℂ) := by
  simp [sourceRatComplexMatrix, sourceRatMatrixCast, Matrix.trace, Matrix.diag_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum]

theorem source_rat_complex_matrix_trace_re (R S : SourceRatMatrix) :
    (Matrix.trace (sourceRatComplexMatrix R S)).re = ((Matrix.trace R : ℚ) : ℝ) := by
  rw [source_rat_complex_matrix_trace]
  simp

def sourceRatFactorReal (R S : SourceRatMatrix) (d : PairIndex → ℚ) : SourceRatMatrix :=
  R * Matrix.diagonal d * R.transpose + S * Matrix.diagonal d * S.transpose

def sourceRatFactorImag (R S : SourceRatMatrix) (d : PairIndex → ℚ) : SourceRatMatrix :=
  S * Matrix.diagonal d * R.transpose - R * Matrix.diagonal d * S.transpose

theorem source_rat_complex_diagonal (d : PairIndex → ℚ) :
    sourceRatComplexMatrix (Matrix.diagonal d) 0 =
      sourceRealDiagonal (fun i => (d i : ℝ)) := by
  ext i j
  by_cases h : i = j <;>
    simp [sourceRatComplexMatrix, sourceRatMatrixCast, sourceRealDiagonal, h]

theorem source_rat_complex_factor_identity (R S : SourceRatMatrix) (d : PairIndex → ℚ) :
    sourceRatComplexMatrix (sourceRatFactorReal R S d) (sourceRatFactorImag R S d) =
      sourceWeightedReconstruction (sourceRatComplexMatrix R S) (fun i => (d i : ℝ)) := by
  rw [sourceWeightedReconstruction, source_column_scaling_eq_diagonal_mul,
    ← source_rat_complex_diagonal, source_rat_complex_matrix_conjTranspose,
    source_rat_complex_matrix_mul, source_rat_complex_matrix_mul]
  simp only [mul_zero, zero_add, sub_zero, mul_neg, sub_neg_eq_add]
  unfold sourceRatFactorReal sourceRatFactorImag
  congr 1
  abel

theorem source_rat_complex_factor_positive (R S : SourceRatMatrix) (d : PairIndex → ℚ)
    (hd : ∀ i, 0 ≤ d i) :
    (sourceRatComplexMatrix (sourceRatFactorReal R S d) (sourceRatFactorImag R S d)).PosSemidef := by
  rw [source_rat_complex_factor_identity]
  apply source_weighted_reconstruction_positive
  intro i
  exact_mod_cast hd i

theorem source_rat_complex_scalar_identity (t : ℚ) :
    sourceRatComplexMatrix (t • (1 : SourceRatMatrix)) 0 =
      (t : ℂ) • (1 : PairOperator) := by
  ext i j
  by_cases h : i = j <;> simp [sourceRatComplexMatrix, sourceRatMatrixCast, h]

end Continuance.SpinReadout
