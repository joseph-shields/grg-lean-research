import Continuance.TidalReconstruction.FiniteContinuation

/-!
# Reflected compact-interval lifts for PUB03

Time reflection transfers the checked left-initial compact-segment
construction to a prescribed state at the right endpoint. Matrix
derivatives are reflected entry by entry to retain their original topology.
-/

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.Operator

variable {dimension : ℕ}

/-- Reflect a within-interval matrix derivative across zero, keeping the
default entrywise matrix topology. -/
theorem matrix_hasDerivWithinAt_reflect_Icc
    (first last time : ℝ)
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (h : HasDerivWithinAt motion derivative (Set.Icc first last) time) :
    HasDerivWithinAt (fun s => motion (-s)) (-derivative)
      (Set.Icc (-last) (-first)) (-time) := by
  have neg_deriv : HasDerivWithinAt (fun s : ℝ => -s) (-1)
      (Set.Icc (-last) (-first)) (-time) :=
    (hasDerivAt_id (-time)).neg.hasDerivWithinAt
  have maps : Set.MapsTo (fun s : ℝ => -s)
      (Set.Icc (-last) (-first)) (Set.Icc first last) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Icc first last) time :=
    (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp h) row)) column
  have at_time : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Icc first last) (- -time) := by
    simpa using entry
  have reflected := at_time.scomp (-time) neg_deriv maps
  simpa only [Function.comp_def, neg_neg, neg_one_smul, Matrix.neg_apply] using reflected

/-- On a bounded compact interval, a continuous right-linear coefficient
admits a lift from a prescribed state at the right endpoint. -/
theorem right_linear_ode_exists_on_compact_segment_from_right
    (first last : ℝ) (first_le : first ≤ last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc first last))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc first last,
      ‖coefficient time‖₊ ≤ bound)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion last = initial ∧
      ContinuousOn motion (Set.Icc first last) ∧
      ∀ time ∈ Set.Icc first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc first last) time := by
  let reflectedCoefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => -(coefficient (-time))
  have reflected_continuous : ContinuousOn reflectedCoefficient
      (Set.Icc (-last) (-first)) := by
    apply ContinuousOn.neg
    apply coefficient_continuous.comp (continuous_neg.continuousOn)
    intro time inside
    exact ⟨by linarith [inside.2], by linarith [inside.1]⟩
  have reflected_bound : ∀ time ∈ Set.Icc (-last) (-first),
      ‖reflectedCoefficient time‖₊ ≤ bound := by
    intro time inside
    have old_time : -time ∈ Set.Icc first last :=
      ⟨by linarith [inside.2], by linarith [inside.1]⟩
    simpa [reflectedCoefficient] using coefficient_norm_bound (-time) old_time
  obtain ⟨reflectedMotion, reflected_initial, reflected_continuous_motion,
    reflected_equation⟩ :=
    right_linear_ode_exists_on_compact_segment_from_left (-last) (-first)
      (by linarith) reflectedCoefficient bound reflected_continuous
      reflected_bound initial
  let motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => reflectedMotion (-time)
  have motion_continuous : ContinuousOn motion (Set.Icc first last) := by
    apply reflected_continuous_motion.comp (continuous_neg.continuousOn)
    intro time inside
    exact ⟨by linarith [inside.2], by linarith [inside.1]⟩
  refine ⟨motion, by simpa [motion] using reflected_initial,
    motion_continuous, ?_⟩
  intro time inside
  have reflected_inside : -time ∈ Set.Icc (-last) (-first) :=
    ⟨by linarith [inside.2], by linarith [inside.1]⟩
  have reflected := matrix_hasDerivWithinAt_reflect_Icc
    (-last) (-first) (-time) reflectedMotion
    (reflectedMotion (-time) * reflectedCoefficient (-time))
    (reflected_equation (-time) reflected_inside)
  simpa [motion, reflectedCoefficient, Matrix.mul_neg] using reflected

/-- A compact-interval lift exists for a prescribed matrix at any initial
time in the interval. The two endpoint constructions meet at that time
and are glued with the derivative checked at the junction. -/
theorem right_linear_ode_exists_on_compact_segment
    (first last : ℝ) (initial_time : Set.Icc first last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc first last))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc first last,
      ‖coefficient time‖₊ ≤ bound)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ContinuousOn motion (Set.Icc first last) ∧
      ∀ time ∈ Set.Icc first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc first last) time := by
  have left_subset : Set.Icc first (initial_time : ℝ) ⊆
      Set.Icc first last := by
    intro time inside
    exact ⟨inside.1, inside.2.trans initial_time.property.2⟩
  have right_subset : Set.Icc (initial_time : ℝ) last ⊆
      Set.Icc first last := by
    intro time inside
    exact ⟨initial_time.property.1.trans inside.1, inside.2⟩
  obtain ⟨left, left_initial, left_continuous, left_equation⟩ :=
    right_linear_ode_exists_on_compact_segment_from_right first initial_time
      initial_time.property.1 coefficient bound
      (coefficient_continuous.mono left_subset)
      (fun time inside => coefficient_norm_bound time (left_subset inside)) initial
  obtain ⟨right, right_initial, right_continuous, right_equation⟩ :=
    right_linear_ode_exists_on_compact_segment_from_left initial_time last
      initial_time.property.2 coefficient bound
      (coefficient_continuous.mono right_subset)
      (fun time inside => coefficient_norm_bound time (right_subset inside)) initial
  obtain ⟨motion, motion_continuous, agrees_left, _, motion_equation⟩ :=
    right_linear_ode_glue_adjacent first initial_time last
      initial_time.property.1 initial_time.property.2 coefficient left right
      left_continuous right_continuous left_equation right_equation
      (left_initial.trans right_initial.symm)
  have at_initial : motion initial_time = left initial_time :=
    agrees_left ⟨initial_time.property.1, le_refl _⟩
  exact ⟨motion, at_initial.trans left_initial,
    motion_continuous, motion_equation⟩

/-- Positive-definite continuous shape data and its continuous derivative
give a lift on every compact segment from any prescribed initial matrix.
The paper's source-C² convention still needs a separate analytic bridge. -/
theorem shape_lift_exists_on_compact_segment_of_posDef
    (first last : ℝ) (initial_time : Set.Icc first last)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram (Set.Icc first last))
    (derivative_continuous : ContinuousOn shapeDerivative (Set.Icc first last))
    (gram_positive : ∀ time ∈ Set.Icc first last, (gram time).PosDef)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ContinuousOn motion (Set.Icc first last) ∧
      ∀ time ∈ Set.Icc first last,
        HasDerivWithinAt motion
          (motion time * shapeLiftCoefficient (gram time)⁻¹
            (shapeDerivative time) skew)
          (Set.Icc first last) time := by
  obtain ⟨bound, bounded⟩ :=
    shape_lift_coefficient_bounded_on_Icc_of_posDef first last
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive
  exact right_linear_ode_exists_on_compact_segment first last initial_time
    (fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew) bound
    (shape_lift_coefficient_continuousOn_of_posDef (Set.Icc first last)
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive)
    bounded initial

end Continuance.TidalReconstruction
