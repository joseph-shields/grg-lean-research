import Continuance.TidalReconstruction.TideAssembly

/-!
# Converse for the PUB03 inverse

An invertible Jacobi motion with the prescribed Gram history has a
constant skew record. Differentiating its Gram identity gives the
symmetric position-velocity product, so the algebraic coefficient
identity forces the same first-order equation as the forward lift.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Differentiating a motion's Gram identity within the admitted
interval identifies the stated shape derivative. -/
theorem shape_derivative_of_gram_motion
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (gram shapeDerivative position velocity :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_equation : ∀ time ∈ interval,
      HasDerivWithinAt gram (shapeDerivative time) interval time)
    (position_equation : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (gram_agreement : Set.EqOn
      (fun time => (position time).transpose * position time)
      gram interval) :
    ∀ time ∈ interval,
      shapeDerivative time =
        (velocity time).transpose * position time +
          (position time).transpose * velocity time := by
  intro time inside
  apply Matrix.ext
  intro row column
  have position_entries : ∀ i j,
      HasDerivWithinAt (fun t => position t i j)
        (velocity time i j) interval time := by
    intro i j
    exact (hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (position_equation time inside)) i)) j
  have product_derivative := gram_entry_derivative_at interval
    position velocity time position_entries row column
  have equality_derivative : HasDerivWithinAt
      (fun t => gram t row column)
      (((velocity time).transpose * position time +
        (position time).transpose * velocity time) row column)
      interval time := by
    apply product_derivative.congr_of_mem
    · intro t ht
      exact congrArg (fun matrix => matrix row column)
        (gram_agreement ht).symm
    · exact inside
  have shape_entry := (hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp (gram_equation time inside)) row)) column
  exact (unique.uniqueDiffWithinAt inside).eq_deriv interval
    shape_entry equality_derivative

/-- An invertible motion with the stated Gram derivative and skew
record must solve the forced first-order lift equation. -/
theorem compatible_motion_forced_equation
    (interval : Set ℝ) (unique : UniqueDiffOn ℝ interval)
    (gram shapeDerivative position velocity :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (gram_equation : ∀ time ∈ interval,
      HasDerivWithinAt gram (shapeDerivative time) interval time)
    (position_equation : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (gram_agreement : Set.EqOn
      (fun time => (position time).transpose * position time)
      gram interval)
    (record_eq : ∀ time ∈ interval,
      relativeMotionPairing (position time) (velocity time) = skew) :
    ∀ time ∈ interval,
      HasDerivWithinAt position
        (position time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time := by
  have derivative_identity := shape_derivative_of_gram_motion
    interval unique gram shapeDerivative position velocity
    gram_equation position_equation gram_agreement
  intro time inside
  have gram_at := gram_agreement inside
  change (position time).transpose * position time = gram time at gram_at
  have position_unit : IsUnit (position time) :=
    position_isUnit_of_posDef_gram (position time)
      (by rw [gram_at]; exact gram_positive time inside)
  have position_inverse : position time * (position time)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (position time)
      ((Matrix.isUnit_iff_isUnit_det (position time)).mp position_unit)
  have gram_inverse : (gram time)⁻¹ *
      ((position time).transpose * position time) = 1 := by
    rw [gram_at]
    exact Matrix.nonsing_inv_mul (gram time)
      (isUnit_iff_ne_zero.mpr ((gram_positive time inside).det_pos).ne')
  have shape_at : shapeDerivative time =
      (position time).transpose * velocity time +
        (velocity time).transpose * position time := by
    rw [derivative_identity time inside]
    abel
  have record_at : skew =
      (position time).transpose * velocity time -
        (velocity time).transpose * position time := by
    simpa only [relativeMotionPairing] using (record_eq time inside).symm
  have velocity_forced := compatible_velocity_forced
    (position time) (position time)⁻¹ (gram time)⁻¹
    (velocity time) (shapeDerivative time) skew position_inverse
    gram_inverse shape_at record_at
  simpa only [← velocity_forced] using position_equation time inside

/-- Every compatible Jacobi motion is a first-order lift for the
constant skew record measured at its initial time. Gram positivity
already supplies the invertibility used by the algebraic converse. -/
theorem jacobi_motion_satisfies_forced_shape_lift
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative position velocity tide :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (gram_agreement : Set.EqOn
      (fun time => (position time).transpose * position time)
      gram interval)
    (position_equation : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (velocity_equation : ∀ time ∈ interval,
      HasDerivWithinAt velocity (-(tide time * position time))
        interval time)
    (tide_symmetric : ∀ time ∈ interval,
      (tide time).transpose = tide time) :
    let skew := relativeMotionPairing
      (position initial_time) (velocity initial_time)
    skew.transpose = -skew ∧
      ∀ time ∈ interval,
        HasDerivWithinAt position
          (position time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time := by
  let skew := relativeMotionPairing
    (position initial_time) (velocity initial_time)
  have record_eq : ∀ time ∈ interval,
      relativeMotionPairing (position time) (velocity time) = skew := by
    intro time inside
    apply relative_motion_pairing_conserved interval connected.convex
      position velocity tide
    · intro t ht row column
      exact (hasDerivWithinAt_pi.mp
        ((hasDerivWithinAt_pi.mp (position_equation t ht)) row)) column
    · intro t ht row column
      exact (hasDerivWithinAt_pi.mp
        ((hasDerivWithinAt_pi.mp (velocity_equation t ht)) row)) column
    · exact tide_symmetric
    · exact inside
    · exact initial_inside
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨_, _, gram_equation⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram
      shapeDerivative gram_C2 derivative_eq
  exact ⟨relative_motion_pairing_skew _ _,
    compatible_motion_forced_equation interval unique gram
      shapeDerivative position velocity skew gram_positive
      gram_equation position_equation gram_agreement record_eq⟩

/-- The reconstructed initial-value solution from the motion's own
constant skew record agrees with that Jacobi motion everywhere on the
admitted interval. This is the full converse clause of Theorem 3.2. -/
theorem jacobi_motion_equals_reconstructed_lift
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative position velocity tide :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (gram_agreement : Set.EqOn
      (fun time => (position time).transpose * position time)
      gram interval)
    (position_equation : ∀ time ∈ interval,
      HasDerivWithinAt position (velocity time) interval time)
    (velocity_equation : ∀ time ∈ interval,
      HasDerivWithinAt velocity (-(tide time * position time))
        interval time)
    (tide_symmetric : ∀ time ∈ interval,
      (tide time).transpose = tide time) :
    ∃ skew : Matrix (Fin dimension) (Fin dimension) ℝ,
      skew.transpose = -skew ∧
      ∃ lift : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
        lift initial_time = position initial_time ∧
        (∀ time ∈ interval,
          HasDerivWithinAt lift
            (lift time * shapeLiftCoefficient (gram time)⁻¹
              (shapeDerivative time) skew) interval time) ∧
        Set.EqOn lift position interval := by
  let skew := relativeMotionPairing
    (position initial_time) (velocity initial_time)
  obtain ⟨skew_symmetric, position_forced⟩ :=
    jacobi_motion_satisfies_forced_shape_lift interval connected
      nontrivial initial_time initial_inside gram shapeDerivative
      position velocity tide gram_C2 derivative_eq gram_positive
      gram_agreement position_equation velocity_equation tide_symmetric
  obtain ⟨lift, lift_initial, lift_equation⟩ :=
    shape_lift_exists_on_ordConnected_of_entrywise_C2 interval
      connected nontrivial initial_time initial_inside gram
      shapeDerivative skew gram_C2 derivative_eq gram_positive
      (position initial_time)
  have agreement := shape_lift_unique_on_ordConnected_of_entrywise_C2
    interval connected nontrivial initial_time initial_inside
    gram shapeDerivative skew gram_C2 derivative_eq gram_positive
    lift position lift_equation position_forced lift_initial
  exact ⟨skew, skew_symmetric, lift, lift_initial, lift_equation,
    agreement⟩

end Continuance.TidalReconstruction
