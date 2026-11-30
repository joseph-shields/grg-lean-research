import Continuance.TidalReconstruction.SegmentGlue

/-!
# Finite-step continuation for the PUB03 matrix lift

An explicit bounded grid with sufficiently short steps carries a lift from
its first point through any finite number of steps. This is a finite
continuation result; it does not yet choose the grid or assemble a lift on
an arbitrary interval.
-/

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.Operator

variable {dimension : ℕ}

/-- The right-linear matrix derivative on a closed segment implies
continuity there in the original entrywise matrix topology. -/
theorem right_linear_ode_continuous_on_Icc
    (first last : ℝ)
    (coefficient motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (equation : ∀ time ∈ Set.Icc first last,
      HasDerivWithinAt motion (motion time * coefficient time)
        (Set.Icc first last) time) :
    ContinuousOn motion (Set.Icc first last) := by
  apply continuousOn_pi.mpr
  intro row
  apply continuousOn_pi.mpr
  intro column time inside
  exact ((hasDerivWithinAt_pi.mp
    ((hasDerivWithinAt_pi.mp (equation time inside)) row)) column).continuousWithinAt

/-- On a bounded monotone grid whose coefficient-weighted steps are short,
Picard existence and adjacent gluing construct a solution through any
specified finite grid index. Each extension preserves the prescribed
value at the first time. -/
theorem right_linear_ode_exists_on_finite_chain
    (first last : ℝ)
    (grid : ℕ → ℝ)
    (grid_zero : grid 0 = first)
    (grid_inside : ∀ index, grid index ∈ Set.Icc first last)
    (grid_step : ∀ index, grid index ≤ grid (index + 1))
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc first last))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc first last,
      ‖coefficient time‖₊ ≤ bound)
    (short : ∀ index,
      (bound : ℝ) * (grid (index + 1) - grid index) ≤ 1 / 2)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∀ index, ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion first = initial ∧
      ContinuousOn motion (Set.Icc first (grid index)) ∧
      ∀ time ∈ Set.Icc first (grid index),
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc first (grid index)) time := by
  intro index
  induction index with
  | zero =>
      have subset : Set.Icc first first ⊆ Set.Icc first last := by
        intro time inside
        exact ⟨inside.1, inside.2.trans (grid_zero ▸ (grid_inside 0).2)⟩
      let start : Set.Icc first first := ⟨first, le_refl _, le_refl _⟩
      obtain ⟨motion, initial_eq, equation⟩ :=
        right_linear_ode_exists_on_uniform_short_segment first first start
          initial coefficient bound (coefficient_continuous.mono subset)
          (fun time inside => coefficient_norm_bound time (subset inside))
          (by simp [start])
      exact ⟨motion, by simpa [start] using initial_eq,
        by rw [grid_zero]; exact
          right_linear_ode_continuous_on_Icc first first coefficient motion equation,
        by rw [grid_zero]; exact equation⟩
  | succ index ih =>
      obtain ⟨motion, initial_eq, continuous, equation⟩ := ih
      have subset : Set.Icc first (grid (index + 1)) ⊆
          Set.Icc first last := by
        intro time inside
        exact ⟨inside.1, inside.2.trans (grid_inside (index + 1)).2⟩
      obtain ⟨extended, extended_continuous, agrees, extended_equation⟩ :=
        right_linear_ode_extend_right_short first (grid index)
          (grid (index + 1)) (grid_inside index).1 (grid_step index)
          coefficient motion bound (coefficient_continuous.mono subset)
          (fun time inside => coefficient_norm_bound time (subset inside))
          continuous equation (short index)
      have at_first : extended first = motion first :=
        agrees ⟨le_refl _, (grid_inside index).1⟩
      exact ⟨extended, at_first.trans initial_eq,
        extended_continuous, extended_equation⟩

/-- A continuous coefficient with a compact-interval norm bound admits a
matrix lift from the left endpoint over the entire compact interval. The
proof chooses an explicit positive step, reaches the right endpoint in
finitely many steps, and applies finite-chain continuation. -/
theorem right_linear_ode_exists_on_compact_segment_from_left
    (first last : ℝ) (first_le : first ≤ last)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc first last))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc first last,
      ‖coefficient time‖₊ ≤ bound)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion first = initial ∧
      ContinuousOn motion (Set.Icc first last) ∧
      ∀ time ∈ Set.Icc first last,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc first last) time := by
  let delta : ℝ := 1 / (2 * (bound : ℝ) + 1)
  have denom_pos : 0 < 2 * (bound : ℝ) + 1 := by positivity
  have delta_pos : 0 < delta := by dsimp [delta]; positivity
  have short_delta : (bound : ℝ) * delta ≤ 1 / 2 := by
    dsimp [delta]
    rw [mul_one_div]
    apply (div_le_iff₀ denom_pos).2
    nlinarith [NNReal.coe_nonneg bound]
  let grid : ℕ → ℝ := fun index => min last (first + (index : ℝ) * delta)
  have grid_zero : grid 0 = first := by
    simp [grid, min_eq_right first_le]
  have grid_inside : ∀ index, grid index ∈ Set.Icc first last := by
    intro index
    dsimp [grid]
    have product_nonneg : 0 ≤ (index : ℝ) * delta :=
      mul_nonneg (by positivity) delta_pos.le
    exact ⟨le_min first_le (by linarith), min_le_left _ _⟩
  have grid_step : ∀ index, grid index ≤ grid (index + 1) := by
    intro index
    dsimp [grid]
    apply min_le_min_left last
    have nonneg : 0 ≤ (index : ℝ) := by positivity
    push_cast
    nlinarith
  have grid_step_le : ∀ index,
      grid (index + 1) - grid index ≤ delta := by
    intro index
    dsimp [grid]
    push_cast
    by_cases h : first + (index : ℝ) * delta ≤ last
    · rw [min_eq_right h]
      have top := min_le_right last (first + ((index + 1 : ℕ) : ℝ) * delta)
      push_cast at top
      nlinarith
    · have h' : last ≤ first + (index : ℝ) * delta := le_of_not_ge h
      rw [min_eq_left h']
      have top := min_le_left last (first + ((index + 1 : ℕ) : ℝ) * delta)
      push_cast at top
      linarith
  have short : ∀ index,
      (bound : ℝ) * (grid (index + 1) - grid index) ≤ 1 / 2 := by
    intro index
    exact (mul_le_mul_of_nonneg_left (grid_step_le index)
      (NNReal.coe_nonneg bound)).trans short_delta
  obtain ⟨index, index_large⟩ := exists_nat_gt ((last - first) / delta)
  have reached : grid index = last := by
    have gap : last - first < (index : ℝ) * delta := by
      exact (div_lt_iff₀ delta_pos).mp index_large
    have at_le : last ≤ first + (index : ℝ) * delta := by linarith
    exact min_eq_left at_le
  obtain ⟨motion, initial_eq, continuous, equation⟩ :=
    right_linear_ode_exists_on_finite_chain first last grid grid_zero
      grid_inside grid_step coefficient bound coefficient_continuous
      coefficient_norm_bound short initial index
  exact ⟨motion, initial_eq, by simpa [reached] using continuous,
    by simpa [reached] using equation⟩

end Continuance.TidalReconstruction
