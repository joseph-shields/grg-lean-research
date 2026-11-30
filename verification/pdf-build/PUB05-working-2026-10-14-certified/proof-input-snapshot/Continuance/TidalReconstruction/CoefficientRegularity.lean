import Continuance.TidalReconstruction.GramAssembly
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity of the PUB03 forced coefficient

The matrix inverse is handled entry by entry through its adjugate and
determinant. This keeps the derivative in the matrix topology used by
the checked interval ODE, including its one-sided endpoint derivatives.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- The determinant is as differentiable on the time set as every matrix
entry, since it is a finite sum of finite products of entries. -/
theorem matrix_det_contDiffOn_of_entries
    (order : WithTop ℕ∞) (interval : Set ℝ)
    (matrix : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (entries : ∀ row column,
      ContDiffOn ℝ order (fun time => matrix time row column) interval) :
    ContDiffOn ℝ order (fun time => (matrix time).det) interval := by
  have terms : ContDiffOn ℝ order
      (fun time => ∑ permutation : Equiv.Perm (Fin dimension),
        Equiv.Perm.sign permutation •
          ∏ index : Fin dimension, matrix time (permutation index) index)
      interval := by
    apply ContDiffOn.sum
    intro permutation _
    apply ContDiffOn.const_smul
    apply contDiffOn_prod
    intro index _
    exact entries (permutation index) index
  simpa only [Matrix.det_apply] using terms

/-- Every adjugate entry is a determinant of a matrix with one constant
row, so it inherits the entrywise regularity of the original matrix. -/
theorem matrix_adjugate_entry_contDiffOn_of_entries
    (order : WithTop ℕ∞) (interval : Set ℝ)
    (matrix : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (entries : ∀ row column,
      ContDiffOn ℝ order (fun time => matrix time row column) interval)
    (row column : Fin dimension) :
    ContDiffOn ℝ order
      (fun time => (matrix time).adjugate row column) interval := by
  have updatedEntries : ∀ i j,
      ContDiffOn ℝ order
        (fun time => (matrix time).updateRow column (Pi.single row 1) i j)
        interval := by
    intro i j
    by_cases h : i = column
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_apply, h, ↓reduceIte] using
        entries i j
  have updatedDet := matrix_det_contDiffOn_of_entries order interval
    (fun time => (matrix time).updateRow column (Pi.single row 1))
    updatedEntries
  simpa only [Matrix.adjugate_apply] using updatedDet

/-- A nonsingular matrix history with differentiable entries has a
differentiable inverse entry by entry. The adjugate formula avoids a
change to the operator-norm topology. -/
theorem matrix_inverse_entry_contDiffOn_of_entries
    (order : WithTop ℕ∞) (interval : Set ℝ)
    (matrix : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (entries : ∀ row column,
      ContDiffOn ℝ order (fun time => matrix time row column) interval)
    (nonsingular : ∀ time ∈ interval, (matrix time).det ≠ 0)
    (row column : Fin dimension) :
    ContDiffOn ℝ order
      (fun time => ((matrix time)⁻¹) row column) interval := by
  have determinant := matrix_det_contDiffOn_of_entries order interval
    matrix entries
  have reciprocal : ContDiffOn ℝ order
      (fun time => ((matrix time).det)⁻¹) interval :=
    determinant.fun_inv nonsingular
  have adjugate := matrix_adjugate_entry_contDiffOn_of_entries
    order interval matrix entries row column
  have product := reciprocal.mul adjugate
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply, smul_eq_mul] using product

/-- The forced coefficient is entrywise C¹ when both Gram and its stated
first derivative are entrywise C¹ and Gram stays nonsingular. -/
theorem shape_lift_coefficient_entry_C1
    (interval : Set ℝ)
    (gram shapeDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C1 : ∀ row column,
      ContDiffOn ℝ 1 (fun time => gram time row column) interval)
    (derivative_C1 : ∀ row column,
      ContDiffOn ℝ 1 (fun time => shapeDerivative time row column)
        interval)
    (nonsingular : ∀ time ∈ interval, (gram time).det ≠ 0)
    (row column : Fin dimension) :
    ContDiffOn ℝ 1
      (fun time =>
        (shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) row column) interval := by
  have sum_C1 : ContDiffOn ℝ 1
      (fun time => ∑ index : Fin dimension,
        ((gram time)⁻¹) row index *
          (shapeDerivative time index column + skew index column))
      interval := by
    apply ContDiffOn.sum
    intro index _
    exact (matrix_inverse_entry_contDiffOn_of_entries 1 interval
      gram gram_C1 nonsingular row index).mul
      ((derivative_C1 index column).add contDiffOn_const)
  have scaled := ContDiffOn.const_smul (1 / 2 : ℝ) sum_C1
  simpa only [shapeLiftCoefficient, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.add_apply, smul_eq_mul] using scaled

/-- Entrywise C¹ regularity provides a continuous matrix derivative
history and the exact within-interval derivative at each admitted time. -/
theorem matrix_C1_derivative_data
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (matrix : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (entries : ∀ row column,
      ContDiffOn ℝ 1 (fun time => matrix time row column) interval) :
    ContinuousOn matrix interval ∧
      ContinuousOn (gramFirstDerivativeWithin interval matrix) interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt matrix
          (gramFirstDerivativeWithin interval matrix time) interval time := by
  have matrix_continuous : ContinuousOn matrix interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    exact (entries row column).continuousOn
  have derivative_continuous : ContinuousOn
      (gramFirstDerivativeWithin interval matrix) interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    exact (entries row column).continuousOn_derivWithin unique
      (by norm_num)
  refine ⟨matrix_continuous, derivative_continuous, ?_⟩
  intro time inside
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  exact ((entries row column).differentiableOn
    (by norm_num) time inside).hasDerivWithinAt

/-- From the manuscript's entrywise C² positive Gram history, the
forced coefficient has a continuous first derivative on the admitted
interval, with one-sided derivatives at included endpoints. -/
theorem shape_lift_coefficient_C1_data_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram shapeDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef) :
    let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => shapeLiftCoefficient (gram time)⁻¹
        (shapeDerivative time) skew
    ContinuousOn coefficient interval ∧
      ContinuousOn (gramFirstDerivativeWithin interval coefficient)
        interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt coefficient
          (gramFirstDerivativeWithin interval coefficient time)
          interval time := by
  let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  have gram_C1 : ∀ row column,
      ContDiffOn ℝ 1 (fun time => gram time row column) interval := by
    intro row column
    exact (gram_C2 row column).of_le (by norm_num)
  have derivative_C1 : ∀ row column,
      ContDiffOn ℝ 1 (fun time => shapeDerivative time row column)
        interval := by
    intro row column
    have first := (gram_C2 row column).derivWithin (m := 1)
      unique (by norm_num)
    exact first.congr (fun time inside =>
      derivative_eq time inside row column)
  have nonsingular : ∀ time ∈ interval, (gram time).det ≠ 0 := by
    intro time inside
    exact ((gram_positive time inside).det_pos).ne'
  have coefficient_entries : ∀ row column,
      ContDiffOn ℝ 1 (fun time => coefficient time row column)
        interval := by
    intro row column
    exact shape_lift_coefficient_entry_C1 interval gram
      shapeDerivative skew gram_C1 derivative_C1 nonsingular
      row column
  exact matrix_C1_derivative_data interval unique coefficient
    coefficient_entries

/-- Every source-level first-order lift is entrywise C² on the admitted
interval. Its acceleration is the continuous derivative of the
first-order velocity, including at included endpoints. -/
theorem shape_lift_C2_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (gram shapeDerivative motion :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time) :
    let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => shapeLiftCoefficient (gram time)⁻¹
        (shapeDerivative time) skew
    let coefficientDerivative :=
      gramFirstDerivativeWithin interval coefficient
    let velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => motion time * coefficient time
    let acceleration : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => velocity time * coefficient time +
        motion time * coefficientDerivative time
    (∀ row column,
      ContDiffOn ℝ 2 (fun time => motion time row column) interval) ∧
      ContinuousOn acceleration interval ∧
      ∀ time ∈ interval,
        HasDerivWithinAt velocity (acceleration time) interval time := by
  let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew
  let coefficientDerivative :=
    gramFirstDerivativeWithin interval coefficient
  obtain ⟨coefficient_continuous, derivative_continuous,
    coefficient_equation⟩ :=
    shape_lift_coefficient_C1_data_of_entrywise_C2 interval connected
      nontrivial gram shapeDerivative skew gram_C2 derivative_eq
      gram_positive
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  exact right_linear_ode_C2_of_C1_coefficient interval unique
    coefficient motion coefficientDerivative coefficient_continuous
    derivative_continuous motion_equation coefficient_equation

end Continuance.TidalReconstruction
