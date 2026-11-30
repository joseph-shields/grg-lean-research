import Continuance.TidalReconstruction.RiccatiTrace
import Mathlib.Tactic

/-!
# PUB03 force attribution boundary

The record determines total acceleration. A linear nongravitational force can
shift the inferred symmetric tide unless free fall is supplied as a premise.
-/

namespace Continuance.TidalReconstruction

private abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Acceleration with a separately named linear nongravitational force. -/
def accelerationWithForce {d : ℕ}
    (position gravity forceGradient : Square d) : Square d :=
  -(gravity * position) + forceGradient * position

/-- The naive gravitational interpretation absorbs the force gradient. -/
theorem apparent_tide_with_force {d : ℕ}
    (position gravity forceGradient : Square d)
    (hUnit : IsUnit position) :
    -(accelerationWithForce position gravity forceGradient * position⁻¹) =
      gravity - forceGradient := by
  have hRight : position * position⁻¹ = 1 :=
    Matrix.mul_nonsing_inv position
      ((Matrix.isUnit_iff_isUnit_det position).mp hUnit)
  unfold accelerationWithForce
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hRight,
    Matrix.mul_one]
  abel

/-- A symmetric force gradient leaves a symmetric apparent tide. -/
theorem apparent_tide_symmetric {d : ℕ}
    (gravity forceGradient : Square d)
    (hGravity : gravity.transpose = gravity)
    (hForce : forceGradient.transpose = forceGradient) :
    (gravity - forceGradient).transpose = gravity - forceGradient := by
  simp [Matrix.transpose_sub, hGravity, hForce]

/-- A common symmetric shift of gravity and force gives the same trajectory. -/
theorem common_force_tide_shift_invisible {d : ℕ}
    (position gravity forceGradient shift : Square d) :
    accelerationWithForce position (gravity + shift)
      (forceGradient + shift) =
        accelerationWithForce position gravity forceGradient := by
  unfold accelerationWithForce
  noncomm_ring

end Continuance.TidalReconstruction
