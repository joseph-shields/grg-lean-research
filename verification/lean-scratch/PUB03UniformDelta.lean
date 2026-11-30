import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction
open scoped Matrix.Norms.Operator

theorem test_uniform_delta {dimension : ℕ}
    (tmin tmax : ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ t ∈ Set.Icc tmin tmax, ‖coefficient t‖₊ ≤ bound) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (time : Set.Icc tmin tmax)
        (initial : Matrix (Fin dimension) (Fin dimension) ℝ),
        ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
          motion time = initial ∧
          ∀ t ∈ Set.Icc (max tmin ((time : ℝ) - delta))
              (min tmax ((time : ℝ) + delta)),
            HasDerivWithinAt motion (motion t * coefficient t)
              (Set.Icc (max tmin ((time : ℝ) - delta))
                (min tmax ((time : ℝ) + delta))) t := by
  let delta : ℝ := 1 / (2 * (bound : ℝ) + 1)
  have denom_pos : 0 < 2 * (bound : ℝ) + 1 := by positivity
  have delta_pos : 0 < delta := by dsimp [delta]; positivity
  have step : (bound : ℝ) * delta ≤ 1 / 2 := by
    dsimp [delta]
    rw [mul_one_div]
    apply (div_le_iff₀ denom_pos).2
    nlinarith [NNReal.coe_nonneg bound]
  refine ⟨delta, delta_pos, ?_⟩
  intro time initial
  exact right_linear_ode_exists_near_time tmin tmax time initial coefficient
    bound delta delta_pos step coefficient_continuous coefficient_norm_bound

end Continuance.TidalReconstruction
