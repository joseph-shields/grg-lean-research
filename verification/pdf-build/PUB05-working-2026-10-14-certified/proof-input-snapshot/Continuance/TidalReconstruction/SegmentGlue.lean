import Continuance.TidalReconstruction.ReverseGrowth

/-!
# Gluing adjacent PUB03 matrix lifts

Two solutions of the same right-linear equation that agree at their common
endpoint form a continuous solution on the combined compact interval. The
within-interval derivative is checked at the junction as well as in each
interior.
-/

namespace Continuance.TidalReconstruction

open ContinuousLinearMap (toSpanSingleton)
open scoped Matrix.Norms.Operator

variable {dimension : ℕ}

/-- Glue two adjacent solutions of the same right-linear matrix ODE. The
shared endpoint is included in both derivative hypotheses. -/
theorem right_linear_ode_glue_adjacent
    (earlier middle later : ℝ)
    (earlier_le : earlier ≤ middle) (middle_le : middle ≤ later)
    (coefficient left right : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (left_continuous : ContinuousOn left (Set.Icc earlier middle))
    (right_continuous : ContinuousOn right (Set.Icc middle later))
    (left_equation : ∀ time ∈ Set.Icc earlier middle,
      HasDerivWithinAt left (left time * coefficient time)
        (Set.Icc earlier middle) time)
    (right_equation : ∀ time ∈ Set.Icc middle later,
      HasDerivWithinAt right (right time * coefficient time)
        (Set.Icc middle later) time)
    (same_middle : left middle = right middle) :
    ∃ glued : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      ContinuousOn glued (Set.Icc earlier later) ∧
      Set.EqOn glued left (Set.Icc earlier middle) ∧
      Set.EqOn glued right (Set.Icc middle later) ∧
      ∀ time ∈ Set.Icc earlier later,
        HasDerivWithinAt glued (glued time * coefficient time)
          (Set.Icc earlier later) time := by
  let glued : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ :=
    fun time => if time ≤ middle then left time else right time
  have eq_left : Set.EqOn glued left (Set.Icc earlier middle) := by
    intro time inside
    simp [glued, inside.2]
  have eq_right : Set.EqOn glued right (Set.Icc middle later) := by
    intro time inside
    by_cases h : time ≤ middle
    · have at_middle : time = middle := le_antisymm h inside.1
      subst time
      simpa [glued] using same_middle
    · simp [glued, h]
  have continuous : ContinuousOn glued (Set.Icc earlier later) := by
    rw [← Set.Icc_union_Icc_eq_Icc earlier_le middle_le]
    exact (left_continuous.congr eq_left).union_of_isClosed
      (right_continuous.congr eq_right) isClosed_Icc isClosed_Icc
  refine ⟨glued, continuous, eq_left, eq_right, ?_⟩
  intro time inside
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have left_derivative : HasDerivWithinAt
      (fun s => glued s row column)
      ((glued time * coefficient time) row column)
      (Set.Icc earlier middle) time := by
    by_cases ht : time ∈ Set.Icc earlier middle
    · have entry := (hasDerivWithinAt_pi.mp
        ((hasDerivWithinAt_pi.mp (left_equation time ht)) row)) column
      have glued_entry : ∀ s ∈ Set.Icc earlier middle,
          glued s row column = left s row column := by
        intro s hs
        rw [eq_left hs]
      simpa only [eq_left ht] using
        entry.congr_of_mem glued_entry ht
    · have outside : time ∉ closure (Set.Icc earlier middle) := by
        rw [isClosed_Icc.closure_eq]
        exact ht
      simpa using (HasFDerivWithinAt.of_notMem_closure
        (f := fun s : ℝ => glued s row column)
        (f' := toSpanSingleton ℝ ((glued time * coefficient time) row column))
        outside).hasDerivWithinAt
  have right_derivative : HasDerivWithinAt
      (fun s => glued s row column)
      ((glued time * coefficient time) row column)
      (Set.Icc middle later) time := by
    by_cases ht : time ∈ Set.Icc middle later
    · have entry := (hasDerivWithinAt_pi.mp
        ((hasDerivWithinAt_pi.mp (right_equation time ht)) row)) column
      have glued_entry : ∀ s ∈ Set.Icc middle later,
          glued s row column = right s row column := by
        intro s hs
        rw [eq_right hs]
      simpa only [eq_right ht] using
        entry.congr_of_mem glued_entry ht
    · have outside : time ∉ closure (Set.Icc middle later) := by
        rw [isClosed_Icc.closure_eq]
        exact ht
      simpa using (HasFDerivWithinAt.of_notMem_closure
        (f := fun s : ℝ => glued s row column)
        (f' := toSpanSingleton ℝ ((glued time * coefficient time) row column))
        outside).hasDerivWithinAt
  simpa only [Set.Icc_union_Icc_eq_Icc earlier_le middle_le] using
    left_derivative.union right_derivative

/-- Extend an existing compact-interval lift by one uniformly short step
to the right. The resulting function agrees with the old lift on its
entire previous interval, including the junction. -/
theorem right_linear_ode_extend_right_short
    (earlier middle later : ℝ)
    (earlier_le : earlier ≤ middle) (middle_le : middle ≤ later)
    (coefficient left : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc earlier later))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc earlier later,
      ‖coefficient time‖₊ ≤ bound)
    (left_continuous : ContinuousOn left (Set.Icc earlier middle))
    (left_equation : ∀ time ∈ Set.Icc earlier middle,
      HasDerivWithinAt left (left time * coefficient time)
        (Set.Icc earlier middle) time)
    (short : (bound : ℝ) * (later - middle) ≤ 1 / 2) :
    ∃ extended : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      ContinuousOn extended (Set.Icc earlier later) ∧
      Set.EqOn extended left (Set.Icc earlier middle) ∧
      ∀ time ∈ Set.Icc earlier later,
        HasDerivWithinAt extended (extended time * coefficient time)
          (Set.Icc earlier later) time := by
  have subset : Set.Icc middle later ⊆ Set.Icc earlier later := by
    intro time inside
    exact ⟨earlier_le.trans inside.1, inside.2⟩
  let start : Set.Icc middle later := ⟨middle, le_refl _, middle_le⟩
  have step : (bound : ℝ) *
      max (later - (start : ℝ)) ((start : ℝ) - middle) ≤ 1 / 2 := by
    simpa [start, sub_self, max_eq_left (sub_nonneg.mpr middle_le)] using short
  obtain ⟨right, same_middle, right_equation⟩ :=
    right_linear_ode_exists_on_uniform_short_segment middle later start
      (left middle) coefficient bound
      (coefficient_continuous.mono subset)
      (fun time inside => coefficient_norm_bound time (subset inside)) step
  have right_continuous : ContinuousOn right (Set.Icc middle later) := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column time inside
    exact ((hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (right_equation time inside)) row)) column).continuousWithinAt
  obtain ⟨extended, extended_continuous, agrees_left, _, equation⟩ :=
    right_linear_ode_glue_adjacent earlier middle later earlier_le middle_le
      coefficient left right left_continuous right_continuous
      left_equation right_equation (by simpa [start] using same_middle.symm)
  exact ⟨extended, extended_continuous, agrees_left, equation⟩

/-- Extend an existing compact-interval lift by one uniformly short step
to the left. This is the companion needed when the prescribed initial time
lies inside the manuscript interval. -/
theorem right_linear_ode_extend_left_short
    (earlier middle later : ℝ)
    (earlier_le : earlier ≤ middle) (middle_le : middle ≤ later)
    (coefficient right : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc earlier later))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc earlier later,
      ‖coefficient time‖₊ ≤ bound)
    (right_continuous : ContinuousOn right (Set.Icc middle later))
    (right_equation : ∀ time ∈ Set.Icc middle later,
      HasDerivWithinAt right (right time * coefficient time)
        (Set.Icc middle later) time)
    (short : (bound : ℝ) * (middle - earlier) ≤ 1 / 2) :
    ∃ extended : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      ContinuousOn extended (Set.Icc earlier later) ∧
      Set.EqOn extended right (Set.Icc middle later) ∧
      ∀ time ∈ Set.Icc earlier later,
        HasDerivWithinAt extended (extended time * coefficient time)
          (Set.Icc earlier later) time := by
  have subset : Set.Icc earlier middle ⊆ Set.Icc earlier later := by
    intro time inside
    exact ⟨inside.1, inside.2.trans middle_le⟩
  let start : Set.Icc earlier middle := ⟨middle, earlier_le, le_refl _⟩
  have step : (bound : ℝ) *
      max (middle - (start : ℝ)) ((start : ℝ) - earlier) ≤ 1 / 2 := by
    simpa [start, sub_self, max_eq_right (sub_nonneg.mpr earlier_le)] using short
  obtain ⟨left, same_middle, left_equation⟩ :=
    right_linear_ode_exists_on_uniform_short_segment earlier middle start
      (right middle) coefficient bound
      (coefficient_continuous.mono subset)
      (fun time inside => coefficient_norm_bound time (subset inside)) step
  have left_continuous : ContinuousOn left (Set.Icc earlier middle) := by
    apply continuousOn_pi.mpr
    intro row
    apply continuousOn_pi.mpr
    intro column time inside
    exact ((hasDerivWithinAt_pi.mp
      ((hasDerivWithinAt_pi.mp (left_equation time inside)) row)) column).continuousWithinAt
  obtain ⟨extended, extended_continuous, _, agrees_right, equation⟩ :=
    right_linear_ode_glue_adjacent earlier middle later earlier_le middle_le
      coefficient left right left_continuous right_continuous
      left_equation right_equation (by simpa [start] using same_middle)
  exact ⟨extended, extended_continuous, agrees_right, equation⟩

end Continuance.TidalReconstruction
