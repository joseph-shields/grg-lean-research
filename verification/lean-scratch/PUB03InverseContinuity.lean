import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.Operator

theorem test_inverse_continuous {dimension : ℕ}
    (interval : Set ℝ)
    (gram : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (continuous : ContinuousOn gram interval)
    (invertible : ∀ time ∈ interval, (gram time).det ≠ 0) :
    ContinuousOn (fun time => (gram time)⁻¹) interval := by
  have determinant_continuous : ContinuousOn (fun time => (gram time).det) interval := by
    fun_prop
  have adjugate_continuous : ContinuousOn (fun time => (gram time).adjugate) interval := by
    fun_prop
  have inverse_determinant_continuous : ContinuousOn (fun time => ((gram time).det)⁻¹) interval :=
    determinant_continuous.inv₀ invertible
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact inverse_determinant_continuous.smul adjugate_continuous

end Continuance.TidalReconstruction
