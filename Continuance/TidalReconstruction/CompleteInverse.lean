import Continuance.TidalReconstruction.ConverseAssembly

/-!
# Source-level complete shape-and-skew inverse for PUB03

The forward theorem collects existence, uniqueness, C² regularity,
Gram preservation, the prescribed skew record and the reconstructed
continuous symmetric tide under the manuscript's interval and shape
hypotheses. The converse and fixed-axis theorems are separate named
declarations in the imported modules.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- The forward clauses of PUB03 Theorem 3.2 under entrywise C² shape
data. The velocity and acceleration are actual within-interval
derivatives, so the tide is `-X''X⁻¹` at every admitted time. -/
theorem complete_shape_skew_inverse_forward
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (skew_symmetric : skew.transpose = -skew)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (initial_gram : initial.transpose * initial = gram initial_time) :
    ∃ motion velocity acceleration tide :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      (∀ time ∈ interval,
        velocity time = motion time *
          shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) ∧
      (∀ time ∈ interval,
        HasDerivWithinAt motion (velocity time) interval time) ∧
      (∀ time ∈ interval,
        HasDerivWithinAt velocity (acceleration time) interval time) ∧
      (∀ row column,
        ContDiffOn ℝ 2 (fun time => motion time row column) interval) ∧
      Set.EqOn (fun time => (motion time).transpose * motion time)
        gram interval ∧
      (∀ time ∈ interval,
        IsUnit (motion time) ∧
        relativeMotionPairing (motion time) (velocity time) = skew ∧
        tide time = -(acceleration time * (motion time)⁻¹) ∧
        (tide time).transpose = tide time ∧
        acceleration time = -(tide time * motion time)) ∧
      ContinuousOn tide interval ∧
      ∀ other : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
        other initial_time = initial →
        (∀ time ∈ interval,
          HasDerivWithinAt other
            (other time * shapeLiftCoefficient (gram time)⁻¹
              (shapeDerivative time) skew) interval time) →
        Set.EqOn other motion interval := by
  obtain ⟨motion, motion_initial, motion_equation,
    gram_agreement, unit_record⟩ :=
    shape_lift_exists_with_observables_of_entrywise_C2 interval
      connected nontrivial initial_time initial_inside gram
      shapeDerivative skew gram_C2 derivative_eq gram_positive
      skew_symmetric initial initial_gram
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
  let tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => -(acceleration time * (motion time)⁻¹)
  obtain ⟨motion_C2, tide_continuous, tide_properties⟩ :=
    shape_lift_tide_of_entrywise_C2 interval connected nontrivial
      gram shapeDerivative motion skew gram_C2 derivative_eq
      gram_positive skew_symmetric motion_equation gram_agreement
  obtain ⟨_, _, coefficient_equation⟩ :=
    shape_lift_coefficient_C1_data_of_entrywise_C2 interval
      connected nontrivial gram shapeDerivative skew gram_C2
      derivative_eq gram_positive
  have velocity_equation : ∀ time ∈ interval,
      HasDerivWithinAt velocity (acceleration time) interval time :=
    right_linear_ode_velocity_has_derivative interval coefficient
      motion coefficientDerivative motion_equation coefficient_equation
  refine ⟨motion, velocity, acceleration, tide, motion_initial,
    (fun _ _ => rfl), motion_equation, velocity_equation,
    motion_C2, gram_agreement, ?_, tide_continuous, ?_⟩
  · intro time inside
    exact ⟨(unit_record time inside).1,
      (unit_record time inside).2,
      rfl, (tide_properties time inside).1,
      (tide_properties time inside).2⟩
  · intro other other_initial other_equation
    exact shape_lift_unique_on_ordConnected_of_entrywise_C2
      interval connected nontrivial initial_time initial_inside
      gram shapeDerivative skew gram_C2 derivative_eq gram_positive
      other motion other_equation motion_equation
      (other_initial.trans motion_initial.symm)

end Continuance.TidalReconstruction
