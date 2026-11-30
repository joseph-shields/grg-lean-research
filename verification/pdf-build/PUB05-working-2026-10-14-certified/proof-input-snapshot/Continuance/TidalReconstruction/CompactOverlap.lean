import Continuance.TidalReconstruction.CompactUniqueness

/-!
# Compatibility of overlapping PUB03 compact lifts

Closed-segment derivatives restrict to smaller closed segments in the
original matrix topology. Compact uniqueness then makes any two lifts
from the same initial matrix agree on the overlap of their domains.
-/

namespace Continuance.TidalReconstruction

variable {dimension : ℕ}

/-- Restrict a matrix-valued within-set derivative to a smaller time set,
entry by entry. -/
theorem matrix_hasDerivWithinAt_mono
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (larger smaller : Set ℝ) (time : ℝ)
    (h : HasDerivWithinAt motion derivative larger time)
    (subset : smaller ⊆ larger) :
    HasDerivWithinAt motion derivative smaller time := by
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  exact ((hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp h) row)) column).mono subset

/-- Two compact lifts of the same coefficient from the same initial matrix
agree on the full intersection of their closed time intervals. -/
theorem right_linear_ode_agrees_on_compact_overlap
    (first_left last_left first_right last_right initial_time : ℝ)
    (initial_left : initial_time ∈ Set.Icc first_left last_left)
    (initial_right : initial_time ∈ Set.Icc first_right last_right)
    (coefficient left right : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_continuous : ContinuousOn coefficient
      (Set.Icc first_left last_left))
    (left_continuous : ContinuousOn left (Set.Icc first_left last_left))
    (right_continuous : ContinuousOn right (Set.Icc first_right last_right))
    (left_equation : ∀ time ∈ Set.Icc first_left last_left,
      HasDerivWithinAt left (left time * coefficient time)
        (Set.Icc first_left last_left) time)
    (right_equation : ∀ time ∈ Set.Icc first_right last_right,
      HasDerivWithinAt right (right time * coefficient time)
        (Set.Icc first_right last_right) time)
    (same_initial : left initial_time = right initial_time) :
    Set.EqOn left right
      (Set.Icc (max first_left first_right) (min last_left last_right)) := by
  let overlap := Set.Icc (max first_left first_right)
    (min last_left last_right)
  have initial_overlap : initial_time ∈ overlap := by
    exact ⟨max_le initial_left.1 initial_right.1,
      le_min initial_left.2 initial_right.2⟩
  have subset_left : overlap ⊆ Set.Icc first_left last_left := by
    intro time inside
    exact ⟨(le_max_left _ _).trans inside.1,
      inside.2.trans (min_le_left _ _)⟩
  have subset_right : overlap ⊆ Set.Icc first_right last_right := by
    intro time inside
    exact ⟨(le_max_right _ _).trans inside.1,
      inside.2.trans (min_le_right _ _)⟩
  exact right_linear_ode_unique_on_compact_segment
    (max first_left first_right) (min last_left last_right)
    ⟨initial_time, initial_overlap⟩ coefficient left right
    (coefficient_continuous.mono subset_left)
    (left_continuous.mono subset_left)
    (right_continuous.mono subset_right)
    (fun time inside => matrix_hasDerivWithinAt_mono left
      (left time * coefficient time) _ _ time
      (left_equation time (subset_left inside)) subset_left)
    (fun time inside => matrix_hasDerivWithinAt_mono right
      (right time * coefficient time) _ _ time
      (right_equation time (subset_right inside)) subset_right)
    same_initial

end Continuance.TidalReconstruction
