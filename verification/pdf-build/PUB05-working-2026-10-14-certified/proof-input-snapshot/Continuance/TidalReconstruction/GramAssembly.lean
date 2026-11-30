import Continuance.TidalReconstruction.LiftSecondRegularity

/-!
# PUB03 Gram agreement on the complete interval

The compact forward and backward uniqueness results propagate an initial
Gram equality to any target time in an order-connected interval. The
derivative conversion is local and works at included endpoints.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- If a lift and a prescribed Gram history solve the same Gram equation
on an order-connected interval and agree initially, they agree at every
admitted time. This theorem does not assume a particular coefficient. -/
theorem lifted_gram_agrees_on_ordConnected
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (motion coefficient gram :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (gram_continuous : ContinuousOn gram interval)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion (motion time * coefficient time)
        interval time)
    (gram_equation : ∀ time ∈ interval,
      HasDerivWithinAt gram
        ((coefficient time).transpose * gram time +
          gram time * coefficient time) interval time)
    (same_initial : (motion initial_time).transpose * motion initial_time =
      gram initial_time) :
    Set.EqOn (fun time => (motion time).transpose * motion time)
      gram interval := by
  let _ : Set.OrdConnected interval := connected
  have motion_continuous : ContinuousOn motion interval := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column time inside
    exact ((hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (motion_equation time inside)) row)) column).continuousWithinAt
  intro target target_inside
  rcases le_total initial_time target with forward | backward
  · have segment_subset : Set.Icc initial_time target ⊆ interval :=
      Set.Icc_subset interval initial_inside target_inside
    have agreement := lifted_gram_agrees_forward initial_time target
      motion coefficient gram
      (motion_continuous.mono segment_subset)
      (coefficient_continuous.mono segment_subset)
      (gram_continuous.mono segment_subset)
      (by
        intro time inside row column
        have time_inside : time ∈ interval :=
          segment_subset ⟨inside.1, inside.2.le⟩
        have nearby : interval ∈ nhdsWithin time (Set.Ici time) :=
          Filter.mem_of_superset
            (Icc_mem_nhdsGE_of_mem ⟨inside.1, inside.2⟩)
            segment_subset
        have derivative := matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin
          motion (motion time * coefficient time) interval
          (Set.Ici time) time (motion_equation time time_inside) nearby
        exact (hasDerivWithinAt_pi.mp
          ((hasDerivWithinAt_pi.mp derivative) row)) column)
      (by
        intro time inside
        have time_inside : time ∈ interval :=
          segment_subset ⟨inside.1, inside.2.le⟩
        have nearby : interval ∈ nhdsWithin time (Set.Ici time) :=
          Filter.mem_of_superset
            (Icc_mem_nhdsGE_of_mem ⟨inside.1, inside.2⟩)
            segment_subset
        exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin
          gram ((coefficient time).transpose * gram time +
            gram time * coefficient time) interval (Set.Ici time)
          time (gram_equation time time_inside) nearby)
      same_initial
    exact agreement ⟨forward, le_refl target⟩
  · have segment_subset : Set.Icc target initial_time ⊆ interval :=
      Set.Icc_subset interval target_inside initial_inside
    have agreement := lifted_gram_agrees_backward target initial_time
      motion coefficient gram
      (motion_continuous.mono segment_subset)
      (coefficient_continuous.mono segment_subset)
      (gram_continuous.mono segment_subset)
      (by
        intro time inside row column
        have time_inside : time ∈ interval :=
          segment_subset ⟨inside.1.le, inside.2⟩
        have nearby : interval ∈ nhdsWithin time (Set.Iic time) :=
          Filter.mem_of_superset
            (Icc_mem_nhdsLE_of_mem ⟨inside.1, inside.2⟩)
            segment_subset
        have derivative := matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin
          motion (motion time * coefficient time) interval
          (Set.Iic time) time (motion_equation time time_inside) nearby
        exact (hasDerivWithinAt_pi.mp
          ((hasDerivWithinAt_pi.mp derivative) row)) column)
      (by
        intro time inside
        have time_inside : time ∈ interval :=
          segment_subset ⟨inside.1.le, inside.2⟩
        have nearby : interval ∈ nhdsWithin time (Set.Iic time) :=
          Filter.mem_of_superset
            (Icc_mem_nhdsLE_of_mem ⟨inside.1, inside.2⟩)
            segment_subset
        exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin
          gram ((coefficient time).transpose * gram time +
            gram time * coefficient time) interval (Set.Iic time)
          time (gram_equation time time_inside) nearby)
      same_initial
    exact agreement ⟨le_refl target, backward⟩

/-- The coefficient prescribed by positive symmetric shape data preserves
the complete Gram history, provided its stated first derivative is the
within-interval derivative of that history. -/
theorem shape_lift_gram_agrees_on_ordConnected
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative motion :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval)
    (gram_derivative : ∀ time ∈ interval,
      HasDerivWithinAt gram (shapeDerivative time) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (derivative_symmetric : ∀ time ∈ interval,
      (shapeDerivative time).transpose = shapeDerivative time)
    (skew_symmetric : skew.transpose = -skew)
    (motion_equation : ∀ time ∈ interval,
      HasDerivWithinAt motion
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (same_initial : (motion initial_time).transpose * motion initial_time =
      gram initial_time) :
    Set.EqOn (fun time => (motion time).transpose * motion time)
      gram interval := by
  let coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew
  have coefficient_continuous : ContinuousOn coefficient interval :=
    shape_lift_coefficient_continuousOn_of_posDef interval gram
      shapeDerivative skew gram_continuous derivative_continuous
      gram_positive
  apply lifted_gram_agrees_on_ordConnected interval connected
    initial_time initial_inside motion coefficient gram
    coefficient_continuous gram_continuous
    motion_equation ?_ same_initial
  intro time inside
  have inverse : gram time * (gram time)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gram time)
      (isUnit_iff_ne_zero.mpr ((gram_positive time inside).det_pos).ne')
  have symmetric : (gram time).transpose = gram time := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gram_positive time inside).isHermitian.eq
  have evolution := lift_coefficient_shape_derivative
    (gram time) (gram time)⁻¹ (shapeDerivative time) skew
    inverse symmetric (derivative_symmetric time inside) skew_symmetric
  convert gram_derivative time inside using 1
  simpa only [coefficient, add_comm] using evolution

/-- Differentiating the equal off-diagonal entries of a symmetric Gram
history gives a symmetric first-derivative history. -/
theorem shape_derivative_symmetric_of_derivWithin
    (interval : Set ℝ)
    (gram shapeDerivative :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_symmetric : ∀ time ∈ interval,
      (gram time).transpose = gram time)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time) :
    ∀ time ∈ interval,
      (shapeDerivative time).transpose = shapeDerivative time := by
  intro time inside
  ext row column
  simp only [Matrix.transpose_apply]
  rw [derivative_eq time inside column row,
    derivative_eq time inside row column]
  apply derivWithin_congr
  · intro s hs
    have symm := gram_symmetric s hs
    exact congrArg (fun matrix => matrix row column) symm
  · have symm := gram_symmetric time inside
    exact congrArg (fun matrix => matrix row column) symm

/-- The manuscript's entrywise C² positive Gram data suffice to force
global Gram agreement for any first-order lift with matching initial Gram. -/
theorem shape_lift_gram_agrees_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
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
    (same_initial : (motion initial_time).transpose * motion initial_time =
      gram initial_time) :
    Set.EqOn (fun time => (motion time).transpose * motion time)
      gram interval := by
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨gram_continuous, derivative_continuous, gram_derivative⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram
      shapeDerivative gram_C2 derivative_eq
  have gram_symmetric : ∀ time ∈ interval,
      (gram time).transpose = gram time := by
    intro time inside
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gram_positive time inside).isHermitian.eq
  have derivative_symmetric :=
    shape_derivative_symmetric_of_derivWithin interval gram
      shapeDerivative gram_symmetric derivative_eq
  exact shape_lift_gram_agrees_on_ordConnected interval connected
    initial_time initial_inside gram shapeDerivative motion skew
    gram_continuous derivative_continuous gram_derivative
    gram_positive derivative_symmetric skew_symmetric
    motion_equation same_initial

/-- Source-level first-order existence with Gram preservation on the
entire admitted interval. The motion's C² regularity and tide remain
separate obligations. -/
theorem shape_lift_exists_with_gram_of_entrywise_C2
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
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      (∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time) ∧
      Set.EqOn (fun time => (motion time).transpose * motion time)
        gram interval := by
  obtain ⟨motion, motion_initial, motion_equation⟩ :=
    shape_lift_exists_on_ordConnected_of_entrywise_C2 interval
      connected nontrivial initial_time initial_inside gram
      shapeDerivative skew gram_C2 derivative_eq gram_positive initial
  refine ⟨motion, motion_initial, motion_equation, ?_⟩
  apply shape_lift_gram_agrees_of_entrywise_C2 interval connected
    nontrivial initial_time initial_inside gram shapeDerivative motion
    skew gram_C2 derivative_eq gram_positive skew_symmetric
    motion_equation
  simpa only [motion_initial] using initial_gram

/-- Gram preservation makes the lift invertible, and the coefficient's
skew identity gives the prescribed relative-motion record. -/
theorem shape_lift_unit_and_skew_record
    (interval : Set ℝ)
    (gram shapeDerivative motion :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (derivative_symmetric : ∀ time ∈ interval,
      (shapeDerivative time).transpose = shapeDerivative time)
    (skew_symmetric : skew.transpose = -skew)
    (gram_agreement : Set.EqOn
      (fun time => (motion time).transpose * motion time) gram interval) :
    ∀ time ∈ interval,
      IsUnit (motion time) ∧
      ((motion time).transpose *
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) -
        (motion time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew).transpose * motion time = skew) := by
  intro time inside
  have gram_at := gram_agreement inside
  change (motion time).transpose * motion time = gram time at gram_at
  constructor
  · apply position_isUnit_of_posDef_gram
    rw [gram_at]
    exact gram_positive time inside
  · have inverse : gram time * (gram time)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (gram time)
        (isUnit_iff_ne_zero.mpr ((gram_positive time inside).det_pos).ne')
    have symmetric : (gram time).transpose = gram time := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (gram_positive time inside).isHermitian.eq
    have record := lift_coefficient_skew_record
      (gram time) (gram time)⁻¹ (shapeDerivative time) skew
      inverse symmetric (derivative_symmetric time inside) skew_symmetric
    calc
      _ = gram time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew -
          (shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew).transpose * gram time := by
          rw [← gram_at]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = skew := record

/-- The source-level first-order reconstruction, Gram preservation,
invertibility and prescribed skew record hold together on the complete
interval. Second regularity and the tidal operator are not included. -/
theorem shape_lift_exists_with_observables_of_entrywise_C2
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
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      (∀ time ∈ interval,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew) interval time) ∧
      Set.EqOn (fun time => (motion time).transpose * motion time)
        gram interval ∧
      ∀ time ∈ interval,
        IsUnit (motion time) ∧
        ((motion time).transpose *
            (motion time * shapeLiftCoefficient (gram time)⁻¹
              (shapeDerivative time) skew) -
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew).transpose * motion time = skew) := by
  obtain ⟨motion, motion_initial, motion_equation, gram_agreement⟩ :=
    shape_lift_exists_with_gram_of_entrywise_C2 interval connected
      nontrivial initial_time initial_inside gram shapeDerivative skew
      gram_C2 derivative_eq gram_positive skew_symmetric initial
      initial_gram
  have gram_symmetric : ∀ time ∈ interval,
      (gram time).transpose = gram time := by
    intro time inside
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gram_positive time inside).isHermitian.eq
  have derivative_symmetric :=
    shape_derivative_symmetric_of_derivWithin interval gram
      shapeDerivative gram_symmetric derivative_eq
  exact ⟨motion, motion_initial, motion_equation, gram_agreement,
    shape_lift_unit_and_skew_record interval gram shapeDerivative
      motion skew gram_positive derivative_symmetric skew_symmetric
      gram_agreement⟩

/-- A constant left matrix factor between initial states persists along
the same right-linear ODE on the entire interval. -/
theorem right_linear_ode_constant_left_factor
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (coefficient first second :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first (first time * coefficient time)
        interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second (second time * coefficient time)
        interval time)
    (factor : Matrix (Fin dimension) (Fin dimension) ℝ)
    (initial_factor : second initial_time = factor * first initial_time) :
    Set.EqOn second (fun time => factor * first time) interval := by
  have factored_equation : ∀ time ∈ interval,
      HasDerivWithinAt (fun t => factor * first t)
        ((factor * first time) * coefficient time) interval time := by
    intro time inside
    have constant_derivative : HasDerivWithinAt
        (fun _ : ℝ => factor) 0 interval time :=
      by
        apply hasDerivWithinAt_pi.mpr
        intro row
        apply hasDerivWithinAt_pi.mpr
        intro column
        exact hasDerivWithinAt_const (x := time) (s := interval)
          (c := factor row column)
    have product_derivative := matrix_mul_hasDerivWithinAt
      interval time (fun _ => factor) first 0
      (first time * coefficient time) constant_derivative
      (first_equation time inside)
    simpa only [zero_mul, zero_add, Matrix.mul_assoc] using
      product_derivative
  exact right_linear_ode_unique_on_ordConnected interval connected
    initial_time initial_inside coefficient second
    (fun time => factor * first time) coefficient_continuous
    second_equation factored_equation initial_factor

/-- Equal positive-definite initial Gram matrices yield one orthogonal
left factor, which the common right-linear flow carries through every
time in the interval. -/
theorem right_linear_ode_fixed_orthogonal_factor
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (coefficient first second :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient interval)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first (first time * coefficient time)
        interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second (second time * coefficient time)
        interval time)
    (initial_positive : Matrix.PosDef
      ((first initial_time).transpose * first initial_time))
    (initial_gram_equal :
      (second initial_time).transpose * second initial_time =
        (first initial_time).transpose * first initial_time) :
    ∃ factor : Matrix (Fin dimension) (Fin dimension) ℝ,
      factor.transpose * factor = 1 ∧
      Set.EqOn second (fun time => factor * first time) interval := by
  have first_unit :=
    position_isUnit_of_posDef_gram (first initial_time) initial_positive
  have first_det_unit :=
    (Matrix.isUnit_iff_isUnit_det (first initial_time)).mp first_unit
  let factor := second initial_time * (first initial_time)⁻¹
  have right_inverse : first initial_time * (first initial_time)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (first initial_time) first_det_unit
  have orthogonal : factor.transpose * factor = 1 :=
    equal_gram_initial_orthogonal (first initial_time)
      (first initial_time)⁻¹ (second initial_time)
      right_inverse initial_gram_equal
  have initial_factor : second initial_time =
      factor * first initial_time := by
    dsimp [factor]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ first_det_unit,
      Matrix.mul_one]
  exact ⟨factor, orthogonal,
    right_linear_ode_constant_left_factor interval connected
      initial_time initial_inside coefficient first second
      coefficient_continuous first_equation second_equation factor
      initial_factor⟩

/-- For fixed source shape and skew record, any two first-order lifts
whose initial Gram is the prescribed shape differ by one orthogonal
left factor throughout the manuscript interval. -/
theorem shape_lift_fixed_orthogonal_factor_of_entrywise_C2
    (interval : Set ℝ) (connected : Set.OrdConnected interval)
    (nontrivial : interval.Nontrivial)
    (initial_time : ℝ) (initial_inside : initial_time ∈ interval)
    (gram shapeDerivative first second :
      ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_C2 : ∀ row column,
      ContDiffOn ℝ 2 (fun time => gram time row column) interval)
    (derivative_eq : ∀ time ∈ interval, ∀ row column,
      shapeDerivative time row column =
        derivWithin (fun s => gram s row column) interval time)
    (gram_positive : ∀ time ∈ interval, (gram time).PosDef)
    (first_equation : ∀ time ∈ interval,
      HasDerivWithinAt first
        (first time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (second_equation : ∀ time ∈ interval,
      HasDerivWithinAt second
        (second time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew) interval time)
    (first_gram : (first initial_time).transpose * first initial_time =
      gram initial_time)
    (second_gram : (second initial_time).transpose * second initial_time =
      gram initial_time) :
    ∃ factor : Matrix (Fin dimension) (Fin dimension) ℝ,
      factor.transpose * factor = 1 ∧
      Set.EqOn second (fun time => factor * first time) interval := by
  have unique := uniqueDiffOn_of_ordConnected_nontrivial interval
    connected nontrivial
  obtain ⟨gram_continuous, derivative_continuous, _⟩ :=
    gram_history_data_of_entrywise_C2 interval unique gram
      shapeDerivative gram_C2 derivative_eq
  have coefficient_continuous :=
    shape_lift_coefficient_continuousOn_of_posDef interval gram
      shapeDerivative skew gram_continuous derivative_continuous
      gram_positive
  apply right_linear_ode_fixed_orthogonal_factor interval connected
    initial_time initial_inside
    (fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew) first second
    coefficient_continuous first_equation second_equation
  · rw [first_gram]
    exact gram_positive initial_time initial_inside
  · rw [first_gram, second_gram]

end Continuance.TidalReconstruction
