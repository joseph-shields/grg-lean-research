import Continuance.TidalReconstruction.InverseODE

open scoped Matrix.Norms.Operator

namespace Continuance.TidalReconstruction

local instance (priority := 10000) (n : ℕ) : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.linftyOpNormedAddCommGroup

theorem test_reverse_deriv {dimension : ℕ}
    (motion : ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (time : ℝ)
    (derivative : Matrix (Fin dimension) (Fin dimension) ℝ)
    (h : HasDerivWithinAt motion derivative (Set.Iic time) time) :
    HasDerivWithinAt (fun s => motion (-s)) (-derivative) (Set.Ici (-time)) (-time) := by
  have neg_deriv : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Set.Ici (-time)) (-time) :=
    (hasDerivAt_id (-time)).neg.hasDerivWithinAt
  have maps : Set.MapsTo (fun s : ℝ => -s) (Set.Ici (-time)) (Set.Iic time) := by
    intro s hs
    simpa only [neg_neg] using (Set.mem_Iic.mpr (neg_le_neg (Set.mem_Ici.mp hs)))
  have h_at : HasDerivWithinAt motion derivative (Set.Iic time) (- -time) := by simpa using h
  have comp := h_at.scomp (-time) neg_deriv maps
  simpa only [Function.comp_def, neg_neg, neg_one_smul] using comp

end Continuance.TidalReconstruction
