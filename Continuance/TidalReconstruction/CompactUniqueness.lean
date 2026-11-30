import Continuance.TidalReconstruction.CompactReflection

/-!
# Uniqueness of compact PUB03 lifts

The existence construction gives derivatives within a whole closed
segment. The ODE uniqueness theorem uses right and left derivatives at
each time. This file checks that conversion entry by entry in the
original matrix topology and then applies uniqueness on both sides of
the prescribed initial time.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Transfer a matrix derivative to a locally equivalent time set. The
entrywise argument preserves the original matrix topology. -/
theorem matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (original target : Set ℝ) (time : ℝ)
    (h : HasDerivWithinAt motion derivative original time)
    (hlocal : original ∈ nhdsWithin time target) :
    HasDerivWithinAt motion derivative target time := by
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  exact ((hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp h) row)) column).mono_of_mem_nhdsWithin hlocal

/-- Two continuous compact-segment solutions of the same right-linear
matrix equation with the same value at any time agree everywhere on that
segment. Its derivative hypotheses exactly match the compact-existence
theorem. -/
theorem right_linear_ode_unique_on_compact_segment
    (first last : ℝ) (initial_time : Set.Icc first last)
    (coefficient left right : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc first last))
    (left_continuous : ContinuousOn left (Set.Icc first last))
    (right_continuous : ContinuousOn right (Set.Icc first last))
    (left_equation : ∀ time ∈ Set.Icc first last,
      HasDerivWithinAt left (left time * coefficient time)
        (Set.Icc first last) time)
    (right_equation : ∀ time ∈ Set.Icc first last,
      HasDerivWithinAt right (right time * coefficient time)
        (Set.Icc first last) time)
    (same_initial : left initial_time = right initial_time) :
    Set.EqOn left right (Set.Icc first last) := by
  have left_subset : Set.Icc first (initial_time : ℝ) ⊆
      Set.Icc first last := by
    intro time inside
    exact ⟨inside.1, inside.2.trans initial_time.property.2⟩
  have right_subset : Set.Icc (initial_time : ℝ) last ⊆
      Set.Icc first last := by
    intro time inside
    exact ⟨initial_time.property.1.trans inside.1, inside.2⟩
  have forward : Set.EqOn left right
      (Set.Icc (initial_time : ℝ) last) := by
    apply right_linear_ode_unique_forward_continuous initial_time last
      coefficient left right
      (coefficient_continuous.mono right_subset)
      (left_continuous.mono right_subset)
      (right_continuous.mono right_subset)
    · intro time inside
      have in_full : time ∈ Set.Icc first last :=
        ⟨initial_time.property.1.trans inside.1, inside.2.le⟩
      exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin left
        (left time * coefficient time) (Set.Icc first last)
        (Set.Ici time) time (left_equation time in_full)
        (Icc_mem_nhdsGE_of_mem ⟨in_full.1, inside.2⟩)
    · intro time inside
      have in_full : time ∈ Set.Icc first last :=
        ⟨initial_time.property.1.trans inside.1, inside.2.le⟩
      exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin right
        (right time * coefficient time) (Set.Icc first last)
        (Set.Ici time) time (right_equation time in_full)
        (Icc_mem_nhdsGE_of_mem ⟨in_full.1, inside.2⟩)
    · exact same_initial
  have backward : Set.EqOn left right
      (Set.Icc first (initial_time : ℝ)) := by
    apply right_linear_ode_unique_backward_continuous first initial_time
      coefficient left right
      (coefficient_continuous.mono left_subset)
      (left_continuous.mono left_subset)
      (right_continuous.mono left_subset)
    · intro time inside
      have in_full : time ∈ Set.Icc first last :=
        ⟨inside.1.le, inside.2.trans initial_time.property.2⟩
      exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin left
        (left time * coefficient time) (Set.Icc first last)
        (Set.Iic time) time (left_equation time in_full)
        (Icc_mem_nhdsLE_of_mem ⟨inside.1, in_full.2⟩)
    · intro time inside
      have in_full : time ∈ Set.Icc first last :=
        ⟨inside.1.le, inside.2.trans initial_time.property.2⟩
      exact matrix_hasDerivWithinAt_mono_of_mem_nhdsWithin right
        (right time * coefficient time) (Set.Icc first last)
        (Set.Iic time) time (right_equation time in_full)
        (Icc_mem_nhdsLE_of_mem ⟨inside.1, in_full.2⟩)
    · exact same_initial
  rw [← Set.Icc_union_Icc_eq_Icc initial_time.property.1 initial_time.property.2]
  exact backward.union forward

/-- The compact lift constructed from positive shape data is unique among
continuous lifts satisfying the same within-interval matrix equation and
the same initial matrix. -/
theorem shape_lift_unique_on_compact_segment_of_posDef
    (first last : ℝ) (initial_time : Set.Icc first last)
    (gram shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (gram_continuous : ContinuousOn gram (Set.Icc first last))
    (derivative_continuous : ContinuousOn shapeDerivative (Set.Icc first last))
    (gram_positive : ∀ time ∈ Set.Icc first last, (gram time).PosDef)
    (left right : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_continuous : ContinuousOn left (Set.Icc first last))
    (right_continuous : ContinuousOn right (Set.Icc first last))
    (left_equation : ∀ time ∈ Set.Icc first last,
      HasDerivWithinAt left
        (left time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew)
        (Set.Icc first last) time)
    (right_equation : ∀ time ∈ Set.Icc first last,
      HasDerivWithinAt right
        (right time * shapeLiftCoefficient (gram time)⁻¹
          (shapeDerivative time) skew)
        (Set.Icc first last) time)
    (same_initial : left initial_time = right initial_time) :
    Set.EqOn left right (Set.Icc first last) := by
  exact right_linear_ode_unique_on_compact_segment first last initial_time
    (fun time => shapeLiftCoefficient (gram time)⁻¹
      (shapeDerivative time) skew) left right
    (shape_lift_coefficient_continuousOn_of_posDef (Set.Icc first last)
      gram shapeDerivative skew gram_continuous derivative_continuous gram_positive)
    left_continuous right_continuous left_equation right_equation same_initial

end Continuance.TidalReconstruction
