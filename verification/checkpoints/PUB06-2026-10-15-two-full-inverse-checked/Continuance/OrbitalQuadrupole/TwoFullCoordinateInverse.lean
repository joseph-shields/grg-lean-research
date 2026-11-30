import Continuance.OrbitalQuadrupole.TwoFullReadings

/-!
# PUB06 Theorem 4.1: the printed inverse in orthonormal coordinates

The manuscript writes an STF matrix with first column `p` and second column
`z`, where compatibility says `p 1 = z 0`. The lemmas below prove that this
matrix returns both requested full vectors. `s ≠ 0` is required exactly where
the difference reading is divided by `s`.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- The first standard coordinate vector. -/
def printedE1 : Vector3 := ![1, 0, 0]
/-- The second standard coordinate vector. -/
def printedE2 : Vector3 := ![0, 1, 0]

/-- The source's displayed symmetric trace-free coordinate matrix. -/
def printedCoordinateTensor (p z : Vector3) : stfSubspace :=
  ⟨stfMatrix ![p 0, z 1, p 1, p 2, z 2],
    stf_matrix_is_stf ![p 0, z 1, p 1, p 2, z 2]⟩

theorem printed_coordinate_tensor_first (p z : Vector3) :
    (printedCoordinateTensor p z).val *ᵥ printedE1 = p := by
  ext i
  fin_cases i <;> simp [printedCoordinateTensor, stfMatrix, printedE1, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]

theorem printed_coordinate_tensor_second (p z : Vector3) (hcompat : p 1 = z 0) :
    (printedCoordinateTensor p z).val *ᵥ printedE2 = z := by
  ext i
  fin_cases i <;> simp [printedCoordinateTensor, stfMatrix, printedE2, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, hcompat]

theorem printed_coordinate_tensor_two_readings (p z : Vector3)
    (c s : ℝ) (hcompat : p 1 = z 0) :
    twoFullReadout printedE1 (c • printedE1 + s • printedE2)
      (printedCoordinateTensor p z) = (p, c • p + s • z) := by
  apply Prod.ext
  · exact printed_coordinate_tensor_first p z
  · simp [twoFullReadout, fullVectorReadout, Matrix.mulVec_add, Matrix.mulVec_smul,
      printed_coordinate_tensor_first, printed_coordinate_tensor_second p z hcompat]

theorem printed_coordinate_compatibility (p z : Vector3) (c s : ℝ) :
    twoFullCompatibility printedE1 (c • printedE1 + s • printedE2)
      (p, c • p + s • z) = s * (z 0 - p 1) := by
  simp [twoFullCompatibility, printedE1, printedE2, dotProduct,
    Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
  ring

theorem printed_coordinate_compatibility_iff (p z : Vector3) (c s : ℝ)
    (hs : s ≠ 0) :
    twoFullCompatibility printedE1 (c • printedE1 + s • printedE2)
      (p, c • p + s • z) = 0 ↔ p 1 = z 0 := by
  rw [printed_coordinate_compatibility, mul_eq_zero]
  simp only [hs, false_or]
  constructor <;> intro h <;> linarith

/-- The second column reading after removing the first-normal contribution. -/
noncomputable def printedCoordinateZ (c s : ℝ) (v1 v2 : Vector3) : Vector3 :=
  (1 / s) • (v2 - c • v1)

theorem printed_coordinate_z_reconstruct (c s : ℝ) (v1 v2 : Vector3)
    (hs : s ≠ 0) :
    c • v1 + s • printedCoordinateZ c s v1 v2 = v2 := by
  ext i
  simp [printedCoordinateZ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp
  ring

/-- Direct substitution of the printed matrix recovers both exact vectors. -/
theorem printed_coordinate_inverse (c s : ℝ) (v1 v2 : Vector3)
    (hs : s ≠ 0)
    (hcompat : twoFullCompatibility printedE1
      (c • printedE1 + s • printedE2) (v1, v2) = 0) :
    twoFullReadout printedE1 (c • printedE1 + s • printedE2)
      (printedCoordinateTensor v1 (printedCoordinateZ c s v1 v2)) = (v1, v2) := by
  have hrecon := printed_coordinate_z_reconstruct c s v1 v2 hs
  have hpz : v1 1 = (printedCoordinateZ c s v1 v2) 0 := by
    apply (printed_coordinate_compatibility_iff v1
      (printedCoordinateZ c s v1 v2) c s hs).mp
    simpa [hrecon] using hcompat
  rw [printed_coordinate_tensor_two_readings v1 (printedCoordinateZ c s v1 v2)
    c s hpz, hrecon]

end Continuance.OrbitalQuadrupole
