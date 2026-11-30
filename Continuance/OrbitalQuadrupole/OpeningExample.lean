import Continuance.OrbitalQuadrupole.PlaneKernel

/-!
# PUB06 opening diagonal source instance

The paper's nonzero diagonal STF tensor is invisible to all three coordinate
plane-turn readings, while their apsidal readings expose its diagonal entries.
-/

namespace Continuance.OrbitalQuadrupole

def openingQuadrupole (ε : ℝ) : Tensor3 :=
  stfMatrix ![ε, 2 * ε, 0, 0, 0]

def openingCoordinateNormal (i : Fin 3) : Vector3 :=
  fun j => if i = j then 1 else 0

theorem opening_quadrupole_eq_printed (ε : ℝ) :
    openingQuadrupole ε = ε • Matrix.diagonal ![(1 : ℝ), 2, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [openingQuadrupole, stfMatrix, Matrix.diagonal, Matrix.smul_apply]
    <;> ring

theorem opening_quadrupole_stf (ε : ℝ) : IsSTF (openingQuadrupole ε) := by
  exact stf_matrix_is_stf _

theorem opening_quadrupole_nonzero (ε : ℝ) (hε : ε ≠ 0) :
    openingQuadrupole ε ≠ 0 := by
  intro h
  have h00 := congrArg (fun Q : Tensor3 => Q 0 0) h
  simp [openingQuadrupole, stfMatrix] at h00
  exact hε h00

theorem opening_coordinate_plane_turns_zero (ε : ℝ) (i : Fin 3) :
    planeReadout (openingQuadrupole ε) (openingCoordinateNormal i) = 0 := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [openingQuadrupole, openingCoordinateNormal, stfMatrix,
      planeReadout, planeProjection, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

theorem opening_coordinate_apsidal_readings (ε : ℝ) (i : Fin 3) :
    apsidalReadout (openingQuadrupole ε) (openingCoordinateNormal i) =
      (![ε, 2 * ε, -3 * ε] : Fin 3 → ℝ) i := by
  fin_cases i <;>
    norm_num [openingQuadrupole, openingCoordinateNormal, stfMatrix,
      apsidalReadout, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

end Continuance.OrbitalQuadrupole
