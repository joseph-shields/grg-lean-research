import Continuance.TidalReconstruction.CoefficientRegularity

/-!
# Continuous symmetric tidal reconstruction for PUB03

The checked first- and second-order lift data provide a continuous
acceleration. A constant relative-motion pairing makes the
position-acceleration pairing symmetric; invertibility then makes the
reconstructed tidal matrix symmetric and continuous.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- An invertible C² motion with constant skew pairing defines a
continuous symmetric tidal operator through `-X''X⁻¹`. The operator
reproduces the acceleration in the Jacobi equation. -/
theorem reconstructed_tide_continuous_symmetric
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (position velocity acceleration :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (record : Matrix (Fin dimension) (Fin dimension) ℝ)
    (position_continuous : ContinuousOn position interval)
    (acceleration_continuous : ContinuousOn acceleration interval)
    (position_derivative : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (velocity_derivative : ∀ time ∈ interval,
      HasDerivWithinAt velocity (acceleration time) interval time)
    (position_unit : ∀ time ∈ interval, IsUnit (position time))
    (record_eq : ∀ time ∈ interval,
      relativeMotionPairing (position time) (velocity time) = record) :
    let tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => -(acceleration time * (position time)⁻¹)
    ContinuousOn tide interval ∧
      ∀ time ∈ interval,
        (tide time).transpose = tide time ∧
        acceleration time = -(tide time * position time) := by
  let tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => -(acceleration time * (position time)⁻¹)
  have nonsingular : ∀ time ∈ interval,
      (position time).det ≠ 0 := by
    intro time inside
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det (position time)).mp
        (position_unit time inside))
  have inverse_continuous := gram_inverse_continuousOn interval
    position position_continuous nonsingular
  have tide_continuous : ContinuousOn tide interval :=
    (acceleration_continuous.mul inverse_continuous).neg
  refine ⟨tide_continuous, ?_⟩
  intro time inside
  have first_entries : ∀ row column,
      HasDerivWithinAt (fun t => position t row column)
        (velocity time row column) interval time := by
    intro row column
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (position_derivative time inside)) row))
      column
  have second_entries : ∀ row column,
      HasDerivWithinAt (fun t => velocity t row column)
        (acceleration time row column) interval time := by
    intro row column
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (velocity_derivative time inside)) row))
      column
  have pairing_symmetric := constant_pairing_implies_symmetric_acceleration
    interval position velocity (acceleration time) time inside
    (unique.uniqueDiffWithinAt inside) first_entries second_entries
    (by
      intro target target_inside
      exact (record_eq target target_inside).trans
        (record_eq time inside).symm)
  have right_inverse : position time * (position time)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (position time)
      ((Matrix.isUnit_iff_isUnit_det (position time)).mp
        (position_unit time inside))
  have left_inverse : (position time)⁻¹ * position time = 1 :=
    Matrix.nonsing_inv_mul (position time)
      ((Matrix.isUnit_iff_isUnit_det (position time)).mp
        (position_unit time inside))
  constructor
  · exact reconstructed_tide_symmetric (position time)
      (position time)⁻¹ (acceleration time) right_inverse
      pairing_symmetric
  · dsimp [tide]
    rw [neg_mul, neg_neg, Matrix.mul_assoc, left_inverse,
      Matrix.mul_one]

/-- The source C² shape history, prescribed skew record and checked
Gram-preserving lift define a continuous symmetric tide on the entire
admitted interval. -/
theorem shape_lift_tide_of_entrywise_C2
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
    (skew_symmetric : skew.transpose = -skew)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (gram_agreement : Set.EqOn
      (fun time => (motion time).transpose * motion time) gram interval) :
    let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => shapeLiftCoefficient (gram time)⁻¹
        (shapeDerivative time) skew
    let coefficientDerivative :=
      gramFirstDerivativeWithin interval coefficient
    let acceleration : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => (motion time * coefficient time) * coefficient time +
        motion time * coefficientDerivative time
    let tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
      fun time => -(acceleration time * (motion time)⁻¹)
    (∀ row column,
      ContDiffOn ℝ 2 (fun time => motion time row column) interval) ∧
      ContinuousOn tide interval ∧
      ∀ time ∈ interval,
        (tide time).transpose = tide time ∧
        acceleration time = -(tide time * motion time) := by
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
  obtain ⟨motion_C2, acceleration_continuous,
    velocity_equation⟩ := shape_lift_C2_of_entrywise_C2 interval
      connected nontrivial gram shapeDerivative motion skew gram_C2
      derivative_eq gram_positive motion_equation
  have motion_continuous : ContinuousOn motion interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column
    exact (motion_C2 row column).continuousOn
  have gram_symmetric : ∀ time ∈ interval,
      (gram time).transpose = gram time := by
    intro time inside
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gram_positive time inside).isHermitian.eq
  have derivative_symmetric :=
    shape_derivative_symmetric_of_derivWithin interval gram
      shapeDerivative gram_symmetric derivative_eq
  have unit_and_record := shape_lift_unit_and_skew_record interval
    gram shapeDerivative motion skew gram_positive
    derivative_symmetric skew_symmetric gram_agreement
  have position_unit : ∀ time ∈ interval, IsUnit (motion time) :=
    fun time inside => (unit_and_record time inside).1
  have record_eq : ∀ time ∈ interval,
      relativeMotionPairing (motion time) (velocity time) = skew := by
    intro time inside
    simpa only [relativeMotionPairing] using
      (unit_and_record time inside).2
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨tide_continuous, tide_properties⟩ :=
    reconstructed_tide_continuous_symmetric interval unique
      motion velocity acceleration skew motion_continuous
      acceleration_continuous motion_equation velocity_equation
      position_unit record_eq
  exact ⟨motion_C2, tide_continuous, tide_properties⟩

end Continuance.TidalReconstruction
