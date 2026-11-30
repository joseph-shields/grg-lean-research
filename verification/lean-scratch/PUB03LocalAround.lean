import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction
open scoped Matrix.Norms.Operator

theorem test_local_around {dimension : ℕ}
    (tmin tmax : ℝ) (time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal) (delta : ℝ) (delta_pos : 0 < delta)
    (step : (bound : ℝ) * delta ≤ 1 / 2)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ t ∈ Set.Icc tmin tmax, ‖coefficient t‖₊ ≤ bound) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion time = initial ∧
      ∀ t ∈ Set.Icc (max tmin ((time : ℝ) - delta))
          (min tmax ((time : ℝ) + delta)),
        HasDerivWithinAt motion (motion t * coefficient t)
          (Set.Icc (max tmin ((time : ℝ) - delta))
            (min tmax ((time : ℝ) + delta))) t := by
  let left := max tmin ((time : ℝ) - delta)
  let right := min tmax ((time : ℝ) + delta)
  have left_le : left ≤ (time : ℝ) := by
    dsimp [left]
    exact max_le time.property.1 (by linarith)
  have time_le : (time : ℝ) ≤ right := by
    dsimp [right]
    exact le_min time.property.2 (by linarith)
  let initial_time : Set.Icc left right := ⟨(time : ℝ), left_le, time_le⟩
  have subset : Set.Icc left right ⊆ Set.Icc tmin tmax := by
    intro t ht
    exact ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have distance : max (right - (time : ℝ)) ((time : ℝ) - left) ≤ delta := by
    apply max_le
    · dsimp [right]
      linarith [min_le_right tmax ((time : ℝ) + delta)]
    · dsimp [left]
      linarith [le_max_right tmin ((time : ℝ) - delta)]
  have short : (bound : ℝ) * max (right - (initial_time : ℝ))
      ((initial_time : ℝ) - left) ≤ 1 / 2 := by
    change (bound : ℝ) * max (right - (time : ℝ)) ((time : ℝ) - left) ≤ 1 / 2
    exact (mul_le_mul_of_nonneg_left distance (by positivity)).trans step
  obtain ⟨motion, initial_eq, equation⟩ :=
    right_linear_ode_exists_on_uniform_short_segment left right initial_time initial
      coefficient bound (coefficient_continuous.mono subset)
      (fun t ht => coefficient_norm_bound t (subset ht)) short
  exact ⟨motion, initial_eq, equation⟩

end Continuance.TidalReconstruction
