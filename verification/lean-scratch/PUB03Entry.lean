import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction

theorem test_entry {dimension : ℕ}
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ) (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (h : HasDerivWithinAt motion derivative (Set.Iic time) time)
    (row column : Fin dimension) :
    HasDerivWithinAt (fun s => motion s row column) (derivative row column)
      (Set.Iic time) time := by
  have hrow := (hasDerivWithinAt_pi.mp h) row
  exact (hasDerivWithinAt_pi.mp hrow) column

end Continuance.TidalReconstruction
