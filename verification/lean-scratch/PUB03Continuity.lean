import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction

open scoped Matrix.Norms.Operator

theorem test_coefficient_continuous {dimension : ℕ}
    (interval : Set ℝ)
    (gramInverse shapeDerivative : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (skew : Matrix (Fin dimension) (Fin dimension) ℝ)
    (inverse_continuous : ContinuousOn gramInverse interval)
    (derivative_continuous : ContinuousOn shapeDerivative interval) :
    ContinuousOn (fun time => shapeLiftCoefficient (gramInverse time) (shapeDerivative time) skew)
      interval := by
  unfold shapeLiftCoefficient
  fun_prop

end Continuance.TidalReconstruction
