import Continuance.TidalReconstruction.MaterialPencil

/-!
# Positive Gram whitening for PUB03

This checks the unnumbered representation following Proposition 4.1.
The inverse square root is the canonical positive square root of G⁻¹.
Only finite-dimensional matrix algebra uses the operator-norm instances.
-/

namespace Continuance.TidalReconstruction

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {dimension : ℕ}

/-- The canonical positive inverse square root of a positive Gram
matrix, expressed as the positive square root of its inverse. -/
noncomputable def positiveGramInverseSqrt
    (gram : Matrix (Fin dimension) (Fin dimension) ℝ) :
    Matrix (Fin dimension) (Fin dimension) ℝ := CFC.sqrt gram⁻¹

/-- The canonical inverse square root is positive, symmetric, squares
to G⁻¹ and whitens G. It also equals the inverse of the positive root. -/
theorem positive_gram_inverse_sqrt_data
    (gram : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : gram.PosDef) :
    let inverseRoot := positiveGramInverseSqrt gram
    inverseRoot.PosDef ∧
      inverseRoot.transpose = inverseRoot ∧
      inverseRoot * inverseRoot = gram⁻¹ ∧
      inverseRoot * gram * inverseRoot = 1 ∧
      (CFC.sqrt gram)⁻¹ = inverseRoot := by
  let inverseRoot := positiveGramInverseSqrt gram
  have inverse_positive := positive.inv
  have root_nonnegative : 0 ≤ inverseRoot := CFC.sqrt_nonneg gram⁻¹
  have root_unit : IsUnit inverseRoot :=
    (CFC.isUnit_sqrt_iff gram⁻¹ inverse_positive.posSemidef.nonneg).mpr
      inverse_positive.isUnit
  have root_positive : inverseRoot.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp root_nonnegative).posDef_iff_isUnit.mpr root_unit
  have root_symmetric : inverseRoot.transpose = inverseRoot := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      root_positive.isHermitian.eq
  have square : inverseRoot * inverseRoot = gram⁻¹ := by
    simpa only [inverseRoot, positiveGramInverseSqrt, pow_two] using
      CFC.sq_sqrt gram⁻¹ inverse_positive.posSemidef.nonneg
  have inverse_right : inverseRoot * inverseRoot⁻¹ = 1 :=
    Matrix.mul_nonsing_inv inverseRoot
      ((Matrix.isUnit_iff_isUnit_det inverseRoot).mp root_unit)
  have gram_inverse : gram * gram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv gram
      ((Matrix.isUnit_iff_isUnit_det gram).mp positive.isUnit)
  have whitening : inverseRoot * gram * inverseRoot = 1 := by
    calc
      _ = (inverseRoot * gram * inverseRoot) *
          (inverseRoot * inverseRoot⁻¹) := by rw [inverse_right, Matrix.mul_one]
      _ = inverseRoot * (gram * (inverseRoot * inverseRoot)) *
          inverseRoot⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [square, gram_inverse, Matrix.mul_one, inverse_right]
  exact ⟨root_positive, root_symmetric, square, whitening,
    positive.posSemidef.inv_sqrt⟩

/-- Whitening a positive Gram factor gives an orthogonal matrix. -/
theorem whitened_gram_factor_orthogonal
    (position gram : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : gram.PosDef)
    (gram_identity : position.transpose * position = gram) :
    let factor := position * positiveGramInverseSqrt gram
    factor.transpose * factor = 1 ∧ factor * factor.transpose = 1 := by
  intro factor
  obtain ⟨_, symmetric, _, whitening, _⟩ :=
    positive_gram_inverse_sqrt_data gram positive
  have orthogonal : factor.transpose * factor = 1 := by
    change (position * positiveGramInverseSqrt gram).transpose *
      (position * positiveGramInverseSqrt gram) = 1
    calc
      _ = positiveGramInverseSqrt gram * (position.transpose * position) *
          positiveGramInverseSqrt gram := by
        simp only [Matrix.transpose_mul, symmetric, Matrix.mul_assoc]
      _ = 1 := by rw [gram_identity]; exact whitening
  exact ⟨orthogonal, mul_eq_one_comm.mp orthogonal⟩

/-- The material form becomes an orthogonal conjugate of the tide.
Its ordinary characteristic polynomial is exactly the tide's. -/
theorem whitened_material_tide_representation
    (position gram material tide : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : gram.PosDef)
    (gram_identity : position.transpose * position = gram)
    (material_identity : position.transpose * tide * position = material) :
    let inverseRoot := positiveGramInverseSqrt gram
    let factor := position * inverseRoot
    let whitened := inverseRoot * material * inverseRoot
    factor.transpose * factor = 1 ∧ factor * factor.transpose = 1 ∧
      whitened = factor.transpose * tide * factor ∧
      whitened.charpoly = tide.charpoly := by
  intro inverseRoot factor whitened
  obtain ⟨_, root_symmetric, _, _, _⟩ :=
    positive_gram_inverse_sqrt_data gram positive
  obtain ⟨orthogonal_left, orthogonal_right⟩ :=
    whitened_gram_factor_orthogonal position gram positive gram_identity
  have representation : whitened = factor.transpose * tide * factor := by
    change positiveGramInverseSqrt gram * material * positiveGramInverseSqrt gram =
      (position * positiveGramInverseSqrt gram).transpose * tide *
        (position * positiveGramInverseSqrt gram)
    rw [← material_identity]
    simp only [Matrix.transpose_mul, root_symmetric, Matrix.mul_assoc]
  refine ⟨orthogonal_left, orthogonal_right, representation, ?_⟩
  rw [representation, Matrix.charpoly_mul_comm (factor.transpose * tide) factor]
  rw [← Matrix.mul_assoc, orthogonal_right, Matrix.one_mul]

/-- The manuscript whitening representation for an actual compatible
motion and its canonical C² shape data, including symmetry and spectrum. -/
theorem compatible_motion_whitened_tide
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    ∀ time ∈ interval,
      let inverseRoot := positiveGramInverseSqrt (gram time)
      let material := materialTidalForm (gram time)⁻¹
        (gramFirstDerivativeWithin interval gram time)
        (gramSecondDerivativeWithin interval gram time)
        (compatibleMotionSkewRecord initial_time motion).val
      let factor := motion.position time * inverseRoot
      let whitened := inverseRoot * material * inverseRoot
      factor.transpose * factor = 1 ∧ factor * factor.transpose = 1 ∧
        whitened = factor.transpose * motion.tide time * factor ∧
        whitened.transpose = whitened ∧
        whitened.charpoly = (motion.tide time).charpoly := by
  intro time inside inverseRoot material factor whitened
  have material_identity := material_tidal_form_of_compatible_motion interval
    connected nontrivial initial_time initial_inside gram gram_C2 gram_positive
    motion time inside
  obtain ⟨orthogonal_left, orthogonal_right, representation, characteristic⟩ :=
    whitened_material_tide_representation (motion.position time) (gram time)
      material (motion.tide time) (gram_positive time inside)
      (motion.gram_agreement inside) material_identity.symm
  exact ⟨orthogonal_left, orthogonal_right, representation,
    material_tide_congruence_symmetric factor (motion.tide time) whitened
      (motion.tide_symmetric time inside) representation.symm, characteristic⟩

end Continuance.TidalReconstruction
