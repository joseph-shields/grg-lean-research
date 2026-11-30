import Continuance.TidalReconstruction.FiniteSampleBounds
import Mathlib.Tactic

/-!
# PUB03 regular-grid illustration

The displayed ripple is a smooth mathematical model, not measured data.
The first derivative and tidal trace are derived from its actual scale path.
-/

namespace Continuance.TidalReconstruction

noncomputable def gridScale (time : ℝ) : ℝ :=
  1 + (1 / 25 : ℝ) * Real.sin (Real.pi * time) ^ 2

noncomputable def gridVelocity (time : ℝ) : ℝ :=
  (2 / 25 : ℝ) * Real.pi * Real.sin (Real.pi * time) *
    Real.cos (Real.pi * time)

noncomputable def gridAcceleration (time : ℝ) : ℝ :=
  (2 / 25 : ℝ) * Real.pi ^ 2 *
    (Real.cos (Real.pi * time) ^ 2 - Real.sin (Real.pi * time) ^ 2)

theorem grid_scale_smooth : ContDiff ℝ ⊤ gridScale := by
  have arg : ContDiff ℝ ⊤ (fun time : ℝ => Real.pi * time) :=
    contDiff_const.mul contDiff_id
  have sine : ContDiff ℝ ⊤ (fun time : ℝ => Real.sin (Real.pi * time)) :=
    Real.contDiff_sin.comp arg
  change ContDiff ℝ ⊤
    (fun time : ℝ => 1 + (1 / 25 : ℝ) * Real.sin (Real.pi * time) ^ 2)
  exact contDiff_const.add (contDiff_const.mul (sine.pow 2))

theorem grid_scale_hasDerivAt (time : ℝ) :
    HasDerivAt gridScale (gridVelocity time) time := by
  have arg : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi time := by
    convert (hasDerivAt_id time).const_mul Real.pi using 1 <;> simp
  have sine := (Real.hasDerivAt_sin (Real.pi * time)).comp time arg
  have h := ((sine.pow 2).const_mul (1 / 25 : ℝ)).const_add 1
  convert h using 1
  · funext t; rfl
  · simp only [gridVelocity, Function.comp_def]
    ring

theorem grid_velocity_hasDerivAt (time : ℝ) :
    HasDerivAt gridVelocity (gridAcceleration time) time := by
  have arg : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi time := by
    convert (hasDerivAt_id time).const_mul Real.pi using 1 <;> simp
  have sine := (Real.hasDerivAt_sin (Real.pi * time)).comp time arg
  have cosine := (Real.hasDerivAt_cos (Real.pi * time)).comp time arg
  have h := (sine.mul cosine).const_mul ((2 / 25 : ℝ) * Real.pi)
  convert h using 1
  · funext t; simp [gridVelocity]; ring
  · simp only [gridAcceleration, Function.comp_def]
    ring

theorem grid_scale_ge_one (time : ℝ) : 1 ≤ gridScale time := by
  unfold gridScale
  nlinarith [sq_nonneg (Real.sin (Real.pi * time))]

theorem grid_scale_le_one_point_zero_four (time : ℝ) :
    gridScale time ≤ 26 / 25 := by
  unfold gridScale
  nlinarith [Real.sin_sq_le_one (Real.pi * time)]

theorem grid_motion_zero_skew (time : ℝ) :
    relativeMotionPairing
      (gridScale time • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (gridVelocity time • 1) = 0 :=
  (scalar_motion_gram_and_zero_skew (dimension := 3)
    (gridScale time) (gridVelocity time)).2

theorem grid_acceleration_cosine (time : ℝ) :
    gridAcceleration time = (2 / 25 : ℝ) * Real.pi ^ 2 *
      Real.cos (2 * Real.pi * time) := by
  have cosine : Real.cos (2 * (Real.pi * time)) =
      Real.cos (Real.pi * time) ^ 2 - Real.sin (Real.pi * time) ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * time)]
  rw [show 2 * Real.pi * time = 2 * (Real.pi * time) by ring, cosine]
  rfl

theorem grid_tidal_trace_formula (time : ℝ) :
    -3 * gridAcceleration time / gridScale time =
      -(6 / 25 : ℝ) * Real.pi ^ 2 *
        Real.cos (2 * Real.pi * time) / gridScale time := by
  rw [grid_acceleration_cosine]
  ring

theorem grid_reconstructed_trace_formula (time : ℝ) :
    3 * scalarReconstructedTide
      ((gridScale time) ^ 2)
      (2 * gridScale time * gridVelocity time)
      (2 * (gridVelocity time ^ 2 + gridScale time * gridAcceleration time)) =
      -(6 / 25 : ℝ) * Real.pi ^ 2 *
        Real.cos (2 * Real.pi * time) / gridScale time := by
  have scale_ne : gridScale time ≠ 0 := by
    have h := grid_scale_ge_one time
    linarith
  rw [scalar_reconstructed_tide_of_scale _ _ _ scale_ne]
  convert grid_tidal_trace_formula time using 1; ring

theorem grid_scale_at_integer (n : ℤ) : gridScale n = 1 := by
  simp [gridScale, mul_comm Real.pi (n : ℝ)]

theorem grid_velocity_at_integer (n : ℤ) : gridVelocity n = 0 := by
  simp [gridVelocity, mul_comm Real.pi (n : ℝ)]

theorem grid_acceleration_at_integer (n : ℤ) :
    gridAcceleration n = (2 / 25 : ℝ) * Real.pi ^ 2 := by
  have hcos : Real.cos ((n : ℝ) * Real.pi) ^ 2 = 1 := by
    rw [← sq_abs, Real.abs_cos_int_mul_pi]
    norm_num
  unfold gridAcceleration
  rw [mul_comm Real.pi (n : ℝ), Real.sin_int_mul_pi, hcos]
  ring

theorem grid_tidal_trace_at_integer (n : ℤ) :
    -3 * gridAcceleration n / gridScale n =
      -(6 / 25 : ℝ) * Real.pi ^ 2 := by
  rw [grid_acceleration_at_integer, grid_scale_at_integer]
  ring

theorem grid_tidal_trace_at_integer_ne_zero (n : ℤ) :
    -3 * gridAcceleration n / gridScale n ≠ 0 := by
  rw [grid_tidal_trace_at_integer]
  have pi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne)

end Continuance.TidalReconstruction
