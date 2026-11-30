import Continuance.TidalReconstruction.CompleteInverse
import Continuance.TidalReconstruction.SkewDimension
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Setoid.Basic

/-!
# Motion fibres for PUB03 Corollary 3.3

The conserved skew record is invariant under a constant orthogonal
left factor. Equal records characterize a fixed-axis relation, and
every skew record is attained. The quotient bijection and the imported
upper-triangle linear equivalence check all clauses of Corollary 3.3.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Every positive Gram matrix has a compatible real initial factor.
Only this finite-dimensional algebra lemma uses the operator norm;
the motion derivatives retain the entrywise topology. -/
theorem positive_gram_initial_factor_exists
    (gram : Matrix (Fin dimension) (Fin dimension) ℝ)
    (positive : gram.PosDef) :
    ∃ initial : Matrix (Fin dimension) (Fin dimension) ℝ,
      initial.transpose * initial = gram := by
  obtain ⟨initial, identity⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp positive.posSemidef.nonneg
  exact ⟨initial, by
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using identity.symm⟩

/-- The skew position-velocity pairing is unchanged by a constant
orthogonal left factor. -/
theorem relative_motion_pairing_orthogonal_left
    (factor position velocity :
      Matrix (Fin dimension) (Fin dimension) ℝ)
    (orthogonal : factor.transpose * factor = 1) :
    relativeMotionPairing (factor * position) (factor * velocity) =
      relativeMotionPairing position velocity := by
  have cross (first second : Matrix (Fin dimension) (Fin dimension) ℝ) :
      (factor * first).transpose * (factor * second) =
        first.transpose * second := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc factor.transpose factor second,
      orthogonal, Matrix.one_mul]
  simp only [relativeMotionPairing, cross]

/-- A fixed orthogonal factor between differentiable motions also
relates their within-interval velocities, so their skew records at
the initial time agree. -/
theorem fixed_axes_preserve_initial_skew_record
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (first second firstVelocity secondVelocity :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (factor : Matrix (Fin dimension) (Fin dimension) ℝ)
    (orthogonal : factor.transpose * factor = 1)
    (first_equation : HasDerivWithinAt first
      (firstVelocity initial_time) interval initial_time)
    (second_equation : HasDerivWithinAt second
      (secondVelocity initial_time) interval initial_time)
    (fixed_axes : Set.EqOn second (fun time => factor * first time)
      interval) :
    relativeMotionPairing (second initial_time)
        (secondVelocity initial_time) =
      relativeMotionPairing (first initial_time)
        (firstVelocity initial_time) := by
  have constant_derivative : HasDerivWithinAt
      (fun _ : ℝ => factor) 0 interval initial_time := by
    apply hasDerivWithinAt_pi.mpr
    intro row
    apply hasDerivWithinAt_pi.mpr
    intro column
    exact hasDerivWithinAt_const (x := initial_time)
      (s := interval) (c := factor row column)
  have factored_derivative : HasDerivWithinAt
      (fun time => factor * first time)
      (factor * firstVelocity initial_time) interval initial_time := by
    simpa only [zero_mul, zero_add] using
      matrix_mul_hasDerivWithinAt interval initial_time
        (fun _ => factor) first 0 (firstVelocity initial_time)
        constant_derivative first_equation
  have velocity_eq : secondVelocity initial_time =
      factor * firstVelocity initial_time := by
    apply Matrix.ext
    intro row column
    have second_entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp second_equation) row)) column
    have factored_entry := (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp factored_derivative) row)) column
    have second_factored : HasDerivWithinAt
        (fun time => second time row column)
        ((factor * firstVelocity initial_time) row column)
        interval initial_time := by
      apply factored_entry.congr_of_mem
      · intro time inside
        exact congrArg (fun matrix => matrix row column)
          (fixed_axes inside)
      · exact initial_inside
    exact (unique.uniqueDiffWithinAt initial_inside).eq_deriv interval
      second_entry second_factored
  rw [fixed_axes initial_inside, velocity_eq]
  exact relative_motion_pairing_orthogonal_left factor
    (first initial_time) (firstVelocity initial_time) orthogonal

/-- Two source-class lifts with equal skew records differ by one
constant orthogonal left factor on the entire admitted interval. -/
theorem equal_skew_records_fixed_axes
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative first second :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (firstSkew secondSkew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first
        (first time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) firstSkew) interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second
        (second time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) secondSkew) interval time)
    (first_gram : (first initial_time).transpose * first initial_time =
      gram initial_time)
    (second_gram : (second initial_time).transpose * second initial_time =
      gram initial_time)
    (records_equal : firstSkew = secondSkew) :
    ∃ factor : Matrix (Fin dimension) (Fin dimension) ℝ,
      factor.transpose * factor = 1 ∧
      Set.EqOn second (fun time => factor * first time) interval := by
  subst secondSkew
  exact shape_lift_fixed_orthogonal_factor_of_entrywise_C2
    interval connected nontrivial initial_time initial_inside
    gram shapeDerivative first second firstSkew gram_C2 derivative_eq
    gram_positive first_equation second_equation first_gram second_gram

/-- A motion admitted by PUB03: a C² position history with prescribed
Gram matrix and a continuous symmetric Jacobi tide. -/
structure CompatibleJacobiMotion
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ) where
  position : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ
  velocity : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ
  tide : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ
  position_derivative : ∀ time ∈ interval,
    HasDerivWithinAt position (velocity time) interval time
  velocity_derivative : ∀ time ∈ interval,
    HasDerivWithinAt velocity (-(tide time * position time)) interval time
  position_C2 : ∀ row column,
    ContDiffOn ℝ 2 (fun time => position time row column) interval
  tide_continuous : ContinuousOn tide interval
  tide_symmetric : ∀ time ∈ interval, (tide time).transpose = tide time
  gram_agreement : Set.EqOn
    (fun time => (position time).transpose * position time) gram interval

/-- The conserved skew record, evaluated at the chosen initial time. -/
def compatibleMotionSkewRecord
    {interval : Set ℝ}
    {gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ}
    (initial_time : ℝ) (motion : CompatibleJacobiMotion interval gram) :
    skewRecordSpace dimension :=
  ⟨relativeMotionPairing (motion.position initial_time)
    (motion.velocity initial_time), relative_motion_pairing_skew _ _⟩

/-- The record does not depend on the time used to evaluate it. -/
theorem compatible_motion_skew_record_independent_time
    {interval : Set ℝ}
    {gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ}
    (connected : Set.OrdConnected interval)
    (motion : CompatibleJacobiMotion interval gram)
    (first_time second_time : ℝ)
    (first_inside : first_time ∈ interval)
    (second_inside : second_time ∈ interval) :
    compatibleMotionSkewRecord first_time motion =
      compatibleMotionSkewRecord second_time motion := by
  apply Subtype.ext
  apply relative_motion_pairing_conserved interval connected.convex
    motion.position motion.velocity motion.tide
  · intro time inside row column
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (motion.position_derivative time inside)) row)) column
  · intro time inside row column
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (motion.velocity_derivative time inside)) row)) column
  · exact motion.tide_symmetric
  · exact first_inside
  · exact second_inside

/-- The position histories differ by one constant orthogonal left
matrix throughout the admitted interval. -/
def sameFixedOrthogonalAxes
    {interval : Set ℝ}
    {gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ}
    (first second : CompatibleJacobiMotion interval gram) : Prop :=
  ∃ factor : Matrix (Fin dimension) (Fin dimension) ℝ,
    factor.transpose * factor = 1 ∧
    Set.EqOn second.position (fun time => factor * first.position time) interval

/-- Fixed orthogonal axes identify exactly the motions with equal
constant skew records. This identifies the geometric quotient relation. -/
theorem same_fixed_axes_iff_skew_record
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (first second : CompatibleJacobiMotion interval gram) :
    sameFixedOrthogonalAxes first second ↔
      compatibleMotionSkewRecord initial_time first =
        compatibleMotionSkewRecord initial_time second := by
  constructor
  · rintro ⟨factor, orthogonal, fixed_axes⟩
    apply Subtype.ext
    exact (fixed_axes_preserve_initial_skew_record interval
      (uniqueDiffOn_of_ordConnected_nontrivial interval connected nontrivial)
      initial_time initial_inside first.position second.position
      first.velocity second.velocity factor orthogonal
      (first.position_derivative initial_time initial_inside)
      (second.position_derivative initial_time initial_inside) fixed_axes).symm
  · intro records_equal
    obtain ⟨_, first_forced⟩ :=
      jacobi_motion_satisfies_forced_shape_lift interval connected
        nontrivial initial_time initial_inside gram shapeDerivative
        first.position first.velocity first.tide gram_C2 derivative_eq
        gram_positive first.gram_agreement first.position_derivative
        first.velocity_derivative first.tide_symmetric
    obtain ⟨_, second_forced⟩ :=
      jacobi_motion_satisfies_forced_shape_lift interval connected
        nontrivial initial_time initial_inside gram shapeDerivative
        second.position second.velocity second.tide gram_C2 derivative_eq
        gram_positive second.gram_agreement second.position_derivative
        second.velocity_derivative second.tide_symmetric
    exact equal_skew_records_fixed_axes interval connected nontrivial
      initial_time initial_inside gram shapeDerivative first.position
      second.position
      (compatibleMotionSkewRecord initial_time first).val
      (compatibleMotionSkewRecord initial_time second).val
      gram_C2 derivative_eq gram_positive first_forced second_forced
      (first.gram_agreement initial_inside)
      (second.gram_agreement initial_inside)
      (congrArg Subtype.val records_equal)

/-- Every skew record is attained by an admitted Jacobi motion;
positive definiteness supplies the compatible initial factor. -/
theorem compatible_motion_skew_record_surjective
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef) :
    Function.Surjective (compatibleMotionSkewRecord initial_time :
      CompatibleJacobiMotion interval gram → skewRecordSpace dimension) := by
  intro skew
  obtain ⟨initial, initial_gram⟩ :=
    positive_gram_initial_factor_exists (gram initial_time)
      (gram_positive initial_time initial_inside)
  obtain ⟨motion, velocity, acceleration, tide, _, _,
    motion_derivative, velocity_derivative, motion_C2,
    gram_agreement, properties, tide_continuous, _⟩ :=
    complete_shape_skew_inverse_forward interval connected nontrivial
      initial_time initial_inside gram shapeDerivative skew.val gram_C2
      derivative_eq gram_positive skew.property initial initial_gram
  let admitted : CompatibleJacobiMotion interval gram := {
    position := motion
    velocity := velocity
    tide := tide
    position_derivative := motion_derivative
    velocity_derivative := by
      intro time inside
      rw [← (properties time inside).2.2.2.2]
      exact velocity_derivative time inside
    position_C2 := motion_C2
    tide_continuous := tide_continuous
    tide_symmetric := fun time inside => (properties time inside).2.2.2.1
    gram_agreement := gram_agreement }
  refine ⟨admitted, ?_⟩
  apply Subtype.ext
  exact (properties initial_time initial_inside).2.1

/-- This record-kernel setoid is exactly the fixed-axis relation by
`same_fixed_axes_iff_skew_record` under the source shape hypotheses. -/
def compatibleMotionAxesSetoid
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (initial_time : ℝ) : Setoid (CompatibleJacobiMotion interval gram) :=
  Setoid.ker (compatibleMotionSkewRecord initial_time)

/-- PUB03 Corollary 3.3: compatible-motion classes modulo constant
orthogonal axes biject with the vector space of skew records.
`skew_record_space_finrank` checks its dimension. -/
noncomputable def compatible_motion_classes_equiv_skew
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef) :
    Quotient (compatibleMotionAxesSetoid interval gram initial_time) ≃
      skewRecordSpace dimension :=
  Setoid.quotientKerEquivOfSurjective
    (compatibleMotionSkewRecord initial_time)
    (compatible_motion_skew_record_surjective interval connected
      nontrivial initial_time initial_inside gram shapeDerivative
      gram_C2 derivative_eq gram_positive)

/-- The quotient bijection sends each motion class to that motion's
actual conserved skew record. -/
theorem compatible_motion_classes_equiv_skew_mk
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (motion : CompatibleJacobiMotion interval gram) :
    compatible_motion_classes_equiv_skew interval connected nontrivial
      initial_time initial_inside gram shapeDerivative gram_C2
      derivative_eq gram_positive
      (Quotient.mk (compatibleMotionAxesSetoid interval gram initial_time) motion) =
      compatibleMotionSkewRecord initial_time motion := rfl

end Continuance.TidalReconstruction
