import Continuance.TidalReconstruction.Whitening
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The sharp distance-only trace bound

This module checks the trace identity in PUB03 Theorem 5.1 and its
attainment and unboundedness clauses under the source shape model.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- The skew-dependent part of the material formula has just one
quadratic trace term; the two linear terms cancel by cyclicity. -/
theorem material_trace_difference
    (gramInverse shapeDerivative secondDerivative skew :
      Matrix (Fin dimension) (Fin dimension) ℝ) :
    Matrix.trace (gramInverse *
      materialTidalForm gramInverse shapeDerivative secondDerivative skew) -
    Matrix.trace (gramInverse *
      materialTidalForm gramInverse shapeDerivative secondDerivative 0) =
      -(1 / 4 : ℝ) *
        Matrix.trace ((gramInverse * skew) * (gramInverse * skew)) := by
  have expand :
      (shapeDerivative - skew) * gramInverse * (shapeDerivative + skew) =
        shapeDerivative * gramInverse * shapeDerivative +
        shapeDerivative * gramInverse * skew -
        skew * gramInverse * shapeDerivative -
        skew * gramInverse * skew := by noncomm_ring
  have cross : Matrix.trace (gramInverse *
      (shapeDerivative * gramInverse * skew)) =
      Matrix.trace (gramInverse *
      (skew * gramInverse * shapeDerivative)) := by
    calc
      _ = Matrix.trace ((gramInverse * shapeDerivative) *
          (gramInverse * skew)) := by congr 1; noncomm_ring
      _ = Matrix.trace ((gramInverse * skew) *
          (gramInverse * shapeDerivative)) := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
  simp only [materialTidalForm, expand, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    sub_zero, Matrix.trace_zero, mul_zero]
  rw [cross]
  have square : gramInverse * (skew * gramInverse * skew) =
      (gramInverse * skew) * (gramInverse * skew) := by noncomm_ring
  rw [square]
  ring

/-- The square of the Frobenius norm, expressed without a square root. -/
noncomputable def frobeniusNormSquared
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) : ℝ :=
  Matrix.trace (matrix.transpose * matrix)

theorem frobenius_norm_squared_nonneg
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :
    0 ≤ frobeniusNormSquared matrix := by
  rw [frobeniusNormSquared, ← Matrix.vec_dotProduct_vec]
  exact Finset.sum_nonneg (fun index _ => mul_self_nonneg _)

theorem frobenius_norm_squared_eq_zero_iff
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :
    frobeniusNormSquared matrix = 0 ↔ matrix = 0 := by
  rw [frobeniusNormSquared, ← Matrix.vec_dotProduct_vec,
    dotProduct_self_eq_zero, Matrix.vec_eq_zero_iff]

/-- Invertibility of the connecting matrix transfers the material
trace back to the physical tidal trace. -/
theorem trace_tide_eq_inverse_gram_material
    (position gram tide : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef)
    (gram_agreement : position.transpose * position = gram) :
    Matrix.trace tide = Matrix.trace
      (gram⁻¹ * (position.transpose * tide * position)) := by
  have position_unit := position_isUnit_of_posDef_gram position
    (by rw [gram_agreement]; exact gram_positive)
  have position_inverse : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp position_unit)
  have gram_inverse : gram⁻¹ * (position.transpose * position) = 1 := by
    rw [gram_agreement]
    exact Matrix.nonsing_inv_mul gram
      (isUnit_iff_ne_zero.mpr gram_positive.det_pos.ne')
  have bridge : position * gram⁻¹ * position.transpose = 1 := by
    calc
      _ = (position * gram⁻¹ * position.transpose) *
          (position * position⁻¹) := by rw [position_inverse, Matrix.mul_one]
      _ = position * (gram⁻¹ * (position.transpose * position)) * position⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gram_inverse]; simpa using position_inverse
  symm
  calc
    _ = Matrix.trace ((gram⁻¹ * position.transpose * tide) * position) := by
      congr 1; noncomm_ring
    _ = Matrix.trace (position * (gram⁻¹ * position.transpose * tide)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((position * gram⁻¹ * position.transpose) * tide) := by
      congr 1; noncomm_ring
    _ = Matrix.trace tide := by rw [bridge, Matrix.one_mul]

/-- Positive-Gram whitening changes the quadratic trace to minus
the Frobenius square of a skew matrix. -/
theorem whitened_skew_trace
    (gram skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef)
    (skew_symmetric : skew.transpose = -skew) :
    -Matrix.trace ((gram⁻¹ * skew) * (gram⁻¹ * skew)) =
      frobeniusNormSquared
        (positiveGramInverseSqrt gram * skew * positiveGramInverseSqrt gram) := by
  let root := positiveGramInverseSqrt gram
  obtain ⟨_, root_symmetric, root_square, _, _⟩ :=
    positive_gram_inverse_sqrt_data gram gram_positive
  change root.transpose = root at root_symmetric
  have whitened_skew : (root * skew * root).transpose = -(root * skew * root) := by
    simp only [Matrix.transpose_mul, root_symmetric, skew_symmetric]
    noncomm_ring
  have trace_square :
      Matrix.trace ((root * skew * root) * (root * skew * root)) =
        Matrix.trace ((gram⁻¹ * skew) * (gram⁻¹ * skew)) := by
    calc
      _ = Matrix.trace (root * (skew * gram⁻¹ * skew) * root) := by
        rw [← root_square]; congr 1; noncomm_ring
      _ = Matrix.trace (root * root * (skew * gram⁻¹ * skew)) := by
        rw [Matrix.trace_mul_comm]
        congr 1
        noncomm_ring
      _ = _ := by rw [root_square]; congr 1; noncomm_ring
  unfold frobeniusNormSquared
  rw [whitened_skew, Matrix.neg_mul, Matrix.trace_neg, trace_square]

/-- The pointwise trace identity, provided the material matrix is the
actual congruence of the physical tide. -/
theorem sharp_trace_gap_algebra
    (position gram shapeDerivative secondDerivative skew tide :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef)
    (gram_agreement : position.transpose * position = gram)
    (skew_symmetric : skew.transpose = -skew)
    (material_agreement :
      materialTidalForm gram⁻¹ shapeDerivative secondDerivative skew =
        position.transpose * tide * position) :
    Matrix.trace tide - Matrix.trace (gram⁻¹ *
      materialTidalForm gram⁻¹ shapeDerivative secondDerivative 0) =
      (1 / 4 : ℝ) * frobeniusNormSquared
        (positiveGramInverseSqrt gram * skew * positiveGramInverseSqrt gram) := by
  calc
    _ = Matrix.trace (gram⁻¹ *
          materialTidalForm gram⁻¹ shapeDerivative secondDerivative skew) -
        Matrix.trace (gram⁻¹ *
          materialTidalForm gram⁻¹ shapeDerivative secondDerivative 0) := by
      rw [trace_tide_eq_inverse_gram_material position gram tide
        gram_positive gram_agreement, ← material_agreement]
    _ = -(1 / 4 : ℝ) *
          Matrix.trace ((gram⁻¹ * skew) * (gram⁻¹ * skew)) :=
      material_trace_difference _ _ _ _
    _ = (1 / 4 : ℝ) *
          (-Matrix.trace ((gram⁻¹ * skew) * (gram⁻¹ * skew))) := by ring
    _ = _ := by rw [whitened_skew_trace gram skew gram_positive skew_symmetric]

/-- Whitening is invertible: its Frobenius square vanishes exactly for
the zero skew record. -/
theorem whitened_skew_norm_zero_iff
    (gram skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : gram.PosDef) :
    frobeniusNormSquared
      (positiveGramInverseSqrt gram * skew * positiveGramInverseSqrt gram) = 0 ↔
      skew = 0 := by
  let root := positiveGramInverseSqrt gram
  have root_positive := (positive_gram_inverse_sqrt_data gram gram_positive).1
  change root.PosDef at root_positive
  have root_unit : IsUnit root := root_positive.isUnit
  have inverse_left : root⁻¹ * root = 1 :=
    Matrix.nonsing_inv_mul root
      ((Matrix.isUnit_iff_isUnit_det root).mp root_unit)
  have inverse_right : root * root⁻¹ = 1 :=
    Matrix.mul_nonsing_inv root
      ((Matrix.isUnit_iff_isUnit_det root).mp root_unit)
  rw [frobenius_norm_squared_eq_zero_iff]
  constructor
  · intro whitened_zero
    calc
      skew = (root⁻¹ * root) * skew * (root * root⁻¹) := by
        rw [inverse_left, inverse_right, Matrix.one_mul, Matrix.mul_one]
      _ = root⁻¹ * (root * skew * root) * root⁻¹ := by noncomm_ring
      _ = 0 := by rw [whitened_zero]; simp
  · intro skew_zero
    rw [skew_zero]
    simp

/-- PUB03 Theorem 5.1's pointwise identity, nonnegative gap and exact
equality condition for every admitted Jacobi motion. -/
theorem compatible_motion_sharp_trace_pointwise
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    ∀ time ∈ interval,
      let baseline := Matrix.trace ((gram time)⁻¹ *
        materialTidalForm (gram time)⁻¹
          (gramFirstDerivativeWithin interval gram time)
          (gramSecondDerivativeWithin interval gram time) 0)
      let record := (compatibleMotionSkewRecord initial_time motion).val
      Matrix.trace (motion.tide time) - baseline =
        (1 / 4 : ℝ) * frobeniusNormSquared
          (positiveGramInverseSqrt (gram time) * record *
            positiveGramInverseSqrt (gram time)) ∧
      baseline ≤ Matrix.trace (motion.tide time) ∧
      (Matrix.trace (motion.tide time) = baseline ↔ record = 0) := by
  intro time inside baseline record
  have material_identity := material_tidal_form_of_compatible_motion
    interval connected nontrivial initial_time initial_inside gram
    gram_C2 gram_positive motion time inside
  have gap := sharp_trace_gap_algebra (motion.position time) (gram time)
    (gramFirstDerivativeWithin interval gram time)
    (gramSecondDerivativeWithin interval gram time) record
    (motion.tide time) (gram_positive time inside)
    (motion.gram_agreement inside)
    (compatibleMotionSkewRecord initial_time motion).property
    material_identity
  have zero_iff := whitened_skew_norm_zero_iff
    (gram time) record (gram_positive time inside)
  refine ⟨gap, ?_, ?_⟩
  · apply sub_nonneg.mp
    rw [gap]
    exact mul_nonneg (by norm_num) (frobenius_norm_squared_nonneg _)
  · constructor
    · intro equality
      have gap_zero : Matrix.trace (motion.tide time) - baseline = 0 :=
        sub_eq_zero.mpr equality
      rw [gap] at gap_zero
      have norm_zero : frobeniusNormSquared
          (positiveGramInverseSqrt (gram time) * record *
            positiveGramInverseSqrt (gram time)) = 0 := by
        nlinarith
      exact zero_iff.mp norm_zero
    · intro record_zero
      apply sub_eq_zero.mp
      rw [gap, record_zero]
      simp [frobeniusNormSquared]

/-- The complete inverse supplies one zero-skew motion; its tide attains
the pointwise trace minimum at every time of the same interval. -/
theorem zero_skew_motion_attains_trace_minimum
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef) :
    ∃ motion : CompatibleJacobiMotion interval gram,
      compatibleMotionSkewRecord initial_time motion = 0 ∧
      ∀ time ∈ interval,
        Matrix.trace (motion.tide time) =
          Matrix.trace ((gram time)⁻¹ *
            materialTidalForm (gram time)⁻¹
              (gramFirstDerivativeWithin interval gram time)
              (gramSecondDerivativeWithin interval gram time) 0) := by
  have surjective := compatible_motion_skew_record_surjective
    interval connected nontrivial initial_time initial_inside gram
    (gramFirstDerivativeWithin interval gram) gram_C2
    (fun _ _ _ _ => rfl) gram_positive
  obtain ⟨motion, record_zero⟩ := surjective (0 : skewRecordSpace dimension)
  refine ⟨motion, record_zero, ?_⟩
  intro time inside
  have pointwise := compatible_motion_sharp_trace_pointwise interval
    connected nontrivial initial_time initial_inside gram gram_C2
    gram_positive motion time inside
  exact pointwise.2.2.mpr (by
    simp only [record_zero, Submodule.coe_zero])

/-- The Frobenius square grows quadratically under a real rescaling. -/
theorem frobenius_norm_squared_smul
    (scalar : ℝ) (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :
    frobeniusNormSquared (scalar • matrix) =
      scalar ^ 2 * frobeniusNormSquared matrix := by
  simp only [frobeniusNormSquared, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- At least two connecting vectors allow a nonzero constant skew record. -/
theorem nonzero_skew_record_of_two_le
    (dimension_at_least_two : 2 ≤ dimension) :
    ∃ record : skewRecordSpace dimension, record ≠ 0 := by
  let first : Fin dimension := ⟨0, by omega⟩
  let second : Fin dimension := ⟨1, by omega⟩
  have ordered : first < second := by simp [first, second]
  let record : skewRecordSpace dimension :=
    skewRecordFromUpper (fun _ => (1 : ℝ))
  refine ⟨record, ?_⟩
  intro record_zero
  have entry : record.val first second = 1 := by
    simp [record, skewRecordFromUpper, ordered]
  have zero_entry : record.val first second = 0 := by
    rw [record_zero]
    rfl
  linarith

/-- A positive quadratic contribution exceeds any prescribed finite bound. -/
theorem positive_quadratic_unbounded
    (coefficient baseline bound : ℝ) (positive : 0 < coefficient) :
    ∃ scalar : ℝ,
      bound < baseline + (1 / 4 : ℝ) * scalar ^ 2 * coefficient := by
  let factor := (1 / 4 : ℝ) * coefficient
  have factor_positive : 0 < factor := by dsimp [factor]; positivity
  obtain ⟨integer, large⟩ :=
    exists_nat_gt (max 1 ((bound - baseline) / factor))
  let scalar : ℝ := integer
  have one_le : (1 : ℝ) ≤ scalar :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) large)
  have quotient_lt : (bound - baseline) / factor < scalar :=
    lt_of_le_of_lt (le_max_right _ _) large
  have linear_bound : bound - baseline < scalar * factor :=
    (div_lt_iff₀ factor_positive).mp quotient_lt
  have square_bound : scalar ≤ scalar ^ 2 := by
    have product_nonneg : 0 ≤ scalar * (scalar - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨scalar, ?_⟩
  have amplified := mul_le_mul_of_nonneg_right square_bound
    (le_of_lt factor_positive)
  dsimp [factor] at *
  nlinarith

/-- In dimension at least two, arbitrary constant skew records realized
by the complete inverse make the tidal trace unbounded above at each time. -/
theorem compatible_motion_trace_no_upper_bound
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (dimension_at_least_two : 2 ≤ dimension) :
    ∀ time ∈ interval, ∀ bound : ℝ,
      ∃ motion : CompatibleJacobiMotion interval gram,
        bound < Matrix.trace (motion.tide time) := by
  obtain ⟨base_record, base_nonzero⟩ :=
    nonzero_skew_record_of_two_le dimension_at_least_two
  have surjective := compatible_motion_skew_record_surjective
    interval connected nontrivial initial_time initial_inside gram
    (gramFirstDerivativeWithin interval gram) gram_C2
    (fun _ _ _ _ => rfl) gram_positive
  intro time inside bound
  let root := positiveGramInverseSqrt (gram time)
  let norm_coefficient := frobeniusNormSquared
    (root * base_record.val * root)
  have coefficient_positive : 0 < norm_coefficient := by
    have nonnegative := frobenius_norm_squared_nonneg
      (root * base_record.val * root)
    have nonzero : norm_coefficient ≠ 0 := by
      intro zero
      have record_zero := (whitened_skew_norm_zero_iff
        (gram time) base_record.val (gram_positive time inside)).mp zero
      apply base_nonzero
      exact Subtype.ext record_zero
    exact lt_of_le_of_ne nonnegative (Ne.symm nonzero)
  let baseline := Matrix.trace ((gram time)⁻¹ *
    materialTidalForm (gram time)⁻¹
      (gramFirstDerivativeWithin interval gram time)
      (gramSecondDerivativeWithin interval gram time) 0)
  obtain ⟨scalar, large⟩ := positive_quadratic_unbounded
    norm_coefficient baseline bound coefficient_positive
  let scaled_record : skewRecordSpace dimension := scalar • base_record
  obtain ⟨motion, record_eq⟩ := surjective scaled_record
  have scaled_norm : frobeniusNormSquared
      (root * scaled_record.val * root) =
      scalar ^ 2 * norm_coefficient := by
    change frobeniusNormSquared
      (root * (scalar • base_record.val) * root) =
      scalar ^ 2 * frobeniusNormSquared
        (root * base_record.val * root)
    calc
      _ = frobeniusNormSquared
          (scalar • (root * base_record.val * root)) := by
            congr 1
            simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := frobenius_norm_squared_smul _ _
  have pointwise := compatible_motion_sharp_trace_pointwise interval
    connected nontrivial initial_time initial_inside gram gram_C2
    gram_positive motion time inside
  have gap := pointwise.1
  have record_value : (compatibleMotionSkewRecord initial_time motion).val =
      scaled_record.val := congrArg Subtype.val record_eq
  rw [record_value] at gap
  change Matrix.trace (motion.tide time) - baseline =
    (1 / 4 : ℝ) * frobeniusNormSquared
      (root * scaled_record.val * root) at gap
  rw [scaled_norm] at gap
  refine ⟨motion, ?_⟩
  nlinarith [large]

end Continuance.TidalReconstruction
