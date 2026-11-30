import Continuance.TidalReconstruction.TraceMinimum
import Mathlib.Tactic

/-!
# PUB03's two-dimensional trace-order counterexample

At the paper's chosen time the Gram matrix is the identity, with the
displayed first and second derivatives and constant skew record. The
material formula gives a tide with larger trace but a negative eigenvalue.
-/

namespace Continuance.TidalReconstruction

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def nonLoewnerPosition (time : ℝ) : M2 := !![1 + time, 0; 0, 1]
def nonLoewnerVelocity : M2 := !![1, 0; 0, 0]
def nonLoewnerGram (time : ℝ) : M2 := !![(1 + time) ^ 2, 0; 0, 1]
def nonLoewnerGramDerivative (time : ℝ) : M2 :=
  !![2 * (1 + time), 0; 0, 0]
def nonLoewnerShapeDerivative : M2 := !![2, 0; 0, 0]
def nonLoewnerSecondDerivative : M2 := !![2, 0; 0, 0]
def nonLoewnerSkew : M2 := !![0, -1; 1, 0]
noncomputable def nonLoewnerTide : M2 := !![1 / 4, -1 / 2; -1 / 2, 1 / 4]

/-- The diagonal zero-skew lift moves ballistically. -/
theorem non_loewner_position_hasDerivAt (time : ℝ) :
    HasDerivAt nonLoewnerPosition nonLoewnerVelocity time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [nonLoewnerPosition, nonLoewnerVelocity] using
      (hasDerivAt_id time).const_add 1
  all_goals
    first
    | simpa [nonLoewnerPosition, nonLoewnerVelocity] using
        (hasDerivAt_const time (0 : ℝ))
    | simpa [nonLoewnerPosition, nonLoewnerVelocity] using
        (hasDerivAt_const time (1 : ℝ))

theorem non_loewner_position_zero_skew (time : ℝ) :
    relativeMotionPairing (nonLoewnerPosition time) nonLoewnerVelocity = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relativeMotionPairing, nonLoewnerPosition, nonLoewnerVelocity,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- The displayed Gram history comes from the ballistic diagonal lift. -/
theorem non_loewner_position_gram (time : ℝ) :
    (nonLoewnerPosition time).transpose * nonLoewnerPosition time =
      nonLoewnerGram time := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonLoewnerPosition, nonLoewnerGram, Matrix.mul_apply,
      Fin.sum_univ_succ, pow_two]

/-- The source Gram history is positive definite on a neighborhood of zero. -/
theorem non_loewner_gram_posDef {time : ℝ} (h : -1 < time) :
    (nonLoewnerGram time).PosDef := by
  have hdiag : nonLoewnerGram time =
      Matrix.diagonal ![(1 + time) ^ 2, (1 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonLoewnerGram, Matrix.diagonal]
  rw [hdiag]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · exact sq_pos_of_pos (by linarith)
  · norm_num

theorem non_loewner_skew_transpose : nonLoewnerSkew.transpose = -nonLoewnerSkew := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nonLoewnerSkew]

/-- The exact source first derivative, including its value at zero. -/
theorem non_loewner_gram_hasDerivAt (time : ℝ) :
    HasDerivAt nonLoewnerGram (nonLoewnerGramDerivative time) time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert (((hasDerivAt_id time).const_add 1).pow 2) using 1
    · funext x
      simp [nonLoewnerGram]
    · simp [nonLoewnerGramDerivative]
  all_goals
    first
    | simpa [nonLoewnerGram, nonLoewnerGramDerivative] using
        (hasDerivAt_const time (0 : ℝ))
    | simpa [nonLoewnerGram, nonLoewnerGramDerivative] using
        (hasDerivAt_const time (1 : ℝ))

theorem non_loewner_gram_derivative_hasDerivAt (time : ℝ) :
    HasDerivAt nonLoewnerGramDerivative nonLoewnerSecondDerivative time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · convert ((hasDerivAt_id time).const_add 1).const_mul 2 using 1 <;>
      simp [nonLoewnerGramDerivative, nonLoewnerSecondDerivative]
  all_goals
    simpa [nonLoewnerGramDerivative, nonLoewnerSecondDerivative] using
      (hasDerivAt_const time (0 : ℝ))

theorem non_loewner_at_zero :
    nonLoewnerPosition 0 = 1 ∧
    nonLoewnerGram 0 = 1 ∧
    nonLoewnerGramDerivative 0 = nonLoewnerShapeDerivative := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [nonLoewnerPosition, nonLoewnerGram,
        nonLoewnerGramDerivative, nonLoewnerShapeDerivative]

/-- Substitution in the actual material-tide formula gives the paper's matrix. -/
theorem non_loewner_material_matrix :
    materialTidalForm (1 : M2) nonLoewnerShapeDerivative
      nonLoewnerSecondDerivative nonLoewnerSkew = nonLoewnerTide := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [materialTidalForm, nonLoewnerShapeDerivative,
      nonLoewnerSecondDerivative, nonLoewnerSkew, nonLoewnerTide,
      Matrix.mul_apply, Fin.sum_univ_succ]

/-- The zero-skew value at the same time is the zero matrix. -/
theorem non_loewner_zero_skew_matrix :
    materialTidalForm (1 : M2) nonLoewnerShapeDerivative
      nonLoewnerSecondDerivative 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [materialTidalForm, nonLoewnerShapeDerivative,
      nonLoewnerSecondDerivative, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The two displayed eigenvalues are exact. -/
theorem non_loewner_negative_eigenvector :
    Matrix.mulVec nonLoewnerTide ![1, (1 : ℝ)] =
      (-1 / 4 : ℝ) • ![1, (1 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [nonLoewnerTide, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem non_loewner_positive_eigenvector :
    Matrix.mulVec nonLoewnerTide ![1, (-1 : ℝ)] =
      (3 / 4 : ℝ) • ![1, (-1 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [nonLoewnerTide, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The material trace rises from zero to one half. -/
theorem non_loewner_trace : Matrix.trace nonLoewnerTide = 1 / 2 := by
  norm_num [nonLoewnerTide, Matrix.trace, Fin.sum_univ_succ]

theorem non_loewner_det : Matrix.det nonLoewnerTide = -3 / 16 := by
  norm_num [nonLoewnerTide, Matrix.det_fin_two]

/-- The complete characteristic polynomial has exactly the printed roots. -/
theorem non_loewner_charpoly :
    Matrix.charpoly nonLoewnerTide =
      (Polynomial.X - Polynomial.C (-1 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C (3 / 4 : ℝ)) := by
  rw [Matrix.charpoly_fin_two, non_loewner_trace, non_loewner_det]
  have hlin : Polynomial.C (1 / 2 : ℝ) =
      Polynomial.C (-1 / 4 : ℝ) + Polynomial.C (3 / 4 : ℝ) := by
    rw [← map_add]
    norm_num
  have hconst : Polynomial.C (-3 / 16 : ℝ) =
      Polynomial.C (-1 / 4 : ℝ) * Polynomial.C (3 / 4 : ℝ) := by
    rw [← map_mul]
    norm_num
  rw [hlin, hconst]
  ring_nf

/-- The larger trace cannot be upgraded to a positive-semidefinite order. -/
theorem non_loewner_not_posSemidef : ¬ nonLoewnerTide.PosSemidef := by
  intro h
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 ![1, (1 : ℝ)]
  rw [non_loewner_negative_eigenvector] at hq
  norm_num [dotProduct, Fin.sum_univ_succ] at hq

end Continuance.TidalReconstruction
