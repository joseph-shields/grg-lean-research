import Continuance.TidalReconstruction.InverseODE

namespace Continuance.TidalReconstruction

theorem test_reverse_deriv_entries {dimension : ℕ}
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
  apply hasDerivWithinAt_pi.mpr
  intro row
  apply hasDerivWithinAt_pi.mpr
  intro column
  have entry : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Iic time) time :=
    (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp h) row)) column
  have entry_at : HasDerivWithinAt (fun s => motion s row column)
      (derivative row column) (Set.Iic time) (- -time) := by simpa using entry
  have reverse := entry_at.scomp (-time) neg_deriv maps
  simpa only [Function.comp_def, neg_neg, neg_one_smul, Matrix.neg_apply] using reverse

end Continuance.TidalReconstruction
