import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction
open scoped Matrix.Norms.Operator

theorem test_uniform_step {dimension : ℕ}
    (tmin tmax : ℝ) (initial_time : Set.Icc tmin tmax)
    (initial : Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (coefficient_bound : NNReal)
    (coefficient_continuous : ContinuousOn coefficient (Set.Icc tmin tmax))
    (coefficient_norm_bound : ∀ time ∈ Set.Icc tmin tmax,
      ‖coefficient time‖₊ ≤ coefficient_bound)
    (short : (coefficient_bound : ℝ) *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤ 1 / 2) :
    ∃ motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ,
      motion initial_time = initial ∧
      ∀ time ∈ Set.Icc tmin tmax,
        HasDerivWithinAt motion (motion time * coefficient time)
          (Set.Icc tmin tmax) time := by
  let radius : NNReal := ‖initial‖₊ + 1
  apply right_linear_ode_exists_on_bounded_short_segment tmin tmax initial_time
    initial coefficient radius coefficient_bound coefficient_continuous
    coefficient_norm_bound
  dsimp [radius]
  have nonneg : 0 ≤ (‖initial‖₊ : ℝ) := by positivity
  have K_nonneg : 0 ≤ (coefficient_bound : ℝ) := by positivity
  have distance_nonneg : 0 ≤ max (tmax - (initial_time : ℝ))
      ((initial_time : ℝ) - tmin) := by
    have h := initial_time.property
    exact le_max_of_le_left (sub_nonneg.mpr h.2)
  exact_mod_cast show ((‖initial‖₊ : ℝ) + ((‖initial‖₊ : ℝ) + 1)) *
      (coefficient_bound : ℝ) *
      max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≤
      (‖initial‖₊ : ℝ) + 1 by
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr (by linarith : (1:ℝ) / 2 - (coefficient_bound : ℝ) * max (tmax - (initial_time : ℝ)) ((initial_time : ℝ) - tmin) ≥ 0))]

end Continuance.TidalReconstruction
