import Continuance.TidalReconstruction.RotatingCamera
import Mathlib.Tactic

/-!
# PUB03 time-dependent ruler

An isotropic time-dependent coordinate scale changes the inferred skew record
and can introduce a false tide even when the physical cloud is static.
-/

namespace Continuance.TidalReconstruction

private abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Product rule for a scalar ruler and a matrix path. -/
theorem ruler_smul_hasDerivAt {d : ℕ}
    (scale : ℝ → ℝ) (X : ℝ → Square d)
    (scale' : ℝ) (X' : Square d) (time : ℝ)
    (hs : HasDerivAt scale scale' time)
    (hX : HasDerivAt X X' time) :
    HasDerivAt (fun t => scale t • X t)
      (scale' • X time + scale time • X') time := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  convert hs.mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j) using 1
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The inferred skew pairing under any differentiable scalar ruler. -/
theorem ruler_skew_scales {d : ℕ}
    (scale scale' : ℝ) (X X' : Square d) :
    relativeMotionPairing (scale • X) (scale' • X + scale • X') =
      scale ^ 2 • relativeMotionPairing X X' := by
  simp only [relativeMotionPairing, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_sub]
  module

/-- The ruler identity applies to the actual differentiated observation. -/
theorem ruler_observed_skew_scales {d : ℕ}
    (scale : ℝ → ℝ) (X : ℝ → Square d)
    (scale' : ℝ) (X' : Square d) (time : ℝ)
    (hs : HasDerivAt scale scale' time)
    (hX : HasDerivAt X X' time) :
    HasDerivAt (fun t => scale t • X t)
      (scale' • X time + scale time • X') time ∧
    relativeMotionPairing (scale time • X time)
      (scale' • X time + scale time • X') =
        scale time ^ 2 • relativeMotionPairing (X time) X' := by
  exact ⟨ruler_smul_hasDerivAt scale X scale' X' time hs hX,
    ruler_skew_scales (scale time) scale' (X time) X'⟩

/-- The time-dependent ruler used in the source example. -/
noncomputable def driftingRulerScale (rate time : ℝ) : ℝ :=
  Real.exp (rate * time)

noncomputable def driftingRulerScaleVelocity (rate time : ℝ) : ℝ :=
  rate * driftingRulerScale rate time

noncomputable def driftingRulerScaleAcceleration (rate time : ℝ) : ℝ :=
  rate ^ 2 * driftingRulerScale rate time

theorem drifting_ruler_scale_hasDerivAt (rate time : ℝ) :
    HasDerivAt (driftingRulerScale rate)
      (driftingRulerScaleVelocity rate time) time := by
  have harg : HasDerivAt (fun t : ℝ => rate * t) rate time := by
    convert (hasDerivAt_id time).const_mul rate using 1 <;> simp
  convert (Real.hasDerivAt_exp (rate * time)).comp time harg using 1
  · rfl
  · simp [driftingRulerScale, driftingRulerScaleVelocity]
    ring

theorem drifting_ruler_velocity_hasDerivAt (rate time : ℝ) :
    HasDerivAt (driftingRulerScaleVelocity rate)
      (driftingRulerScaleAcceleration rate time) time := by
  convert (drifting_ruler_scale_hasDerivAt rate time).const_mul rate using 1
  · rfl
  · simp [driftingRulerScaleVelocity, driftingRulerScaleAcceleration]
    ring

/-- Static physical cloud seen through the changing ruler. -/
noncomputable def driftingRulerObserved {d : ℕ}
    (rate time : ℝ) : Square d :=
  driftingRulerScale rate time • 1

noncomputable def driftingRulerObservedVelocity {d : ℕ}
    (rate time : ℝ) : Square d :=
  driftingRulerScaleVelocity rate time • 1

noncomputable def driftingRulerObservedAcceleration {d : ℕ}
    (rate time : ℝ) : Square d :=
  driftingRulerScaleAcceleration rate time • 1

theorem drifting_ruler_observed_hasDerivAt {d : ℕ} (rate time : ℝ) :
    HasDerivAt (driftingRulerObserved (d := d) rate)
      (driftingRulerObservedVelocity rate time) time := by
  change HasDerivAt
    (fun t => driftingRulerScale rate t • (1 : Square d))
    (driftingRulerScaleVelocity rate time • (1 : Square d)) time
  simpa only [add_zero, smul_zero] using
    ruler_smul_hasDerivAt (d := d) (driftingRulerScale rate)
      (fun _ => (1 : Square d))
      (driftingRulerScaleVelocity rate time) 0 time
      (drifting_ruler_scale_hasDerivAt rate time)
      (camera_matrix_const_hasDerivAt 1 time)

theorem drifting_ruler_observed_velocity_hasDerivAt {d : ℕ}
    (rate time : ℝ) :
    HasDerivAt (driftingRulerObservedVelocity (d := d) rate)
      (driftingRulerObservedAcceleration rate time) time := by
  change HasDerivAt
    (fun t => driftingRulerScaleVelocity rate t • (1 : Square d))
    (driftingRulerScaleAcceleration rate time • (1 : Square d)) time
  simpa only [add_zero, smul_zero] using
    ruler_smul_hasDerivAt (d := d) (driftingRulerScaleVelocity rate)
      (fun _ => (1 : Square d))
      (driftingRulerScaleAcceleration rate time) 0 time
      (drifting_ruler_velocity_hasDerivAt rate time)
      (camera_matrix_const_hasDerivAt 1 time)

/-- The source's constant zero skew despite a drifting ruler. -/
theorem drifting_ruler_zero_skew {d : ℕ} (rate time : ℝ) :
    relativeMotionPairing (driftingRulerObserved (d := d) rate time)
      (driftingRulerObservedVelocity rate time) = 0 := by
  change relativeMotionPairing
    (driftingRulerScale rate time • (1 : Square d))
    (driftingRulerScaleVelocity rate time • (1 : Square d)) = 0
  convert ruler_skew_scales (d := d)
    (driftingRulerScale rate time)
    (driftingRulerScaleVelocity rate time) (1 : Square d) 0 using 1
  · simp
  · simp [relativeMotionPairing]

/-- The naive coordinate tide is exactly minus the squared drift rate. -/
theorem drifting_ruler_false_tide {d : ℕ} (rate time : ℝ) :
    -(driftingRulerObservedAcceleration (d := d) rate time) *
      (driftingRulerObserved rate time)⁻¹ =
      -(rate ^ 2 • (1 : Square d)) := by
  have hs : driftingRulerScale rate time ≠ 0 :=
    Real.exp_ne_zero _
  have hinv : (driftingRulerObserved (d := d) rate time)⁻¹ =
      (driftingRulerScale rate time)⁻¹ • (1 : Square d) := by
    apply Matrix.inv_eq_left_inv
    simp [driftingRulerObserved, smul_smul, hs]
  rw [hinv]
  calc
    _ = -((driftingRulerScaleAcceleration rate time *
          (driftingRulerScale rate time)⁻¹) • (1 : Square d)) := by
      simp [driftingRulerObservedAcceleration, smul_smul, mul_comm]
    _ = -(rate ^ 2 • (1 : Square d)) := by
      congr 1
      dsimp [driftingRulerScaleAcceleration]
      field_simp [hs]

end Continuance.TidalReconstruction
