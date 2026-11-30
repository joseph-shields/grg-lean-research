import Continuance.OrbitalQuadrupole.TwoFullDiagonalFrame

/-!
# PUB06 Proposition 4.2: physical STF coordinate linear equivalence

The normalized five coordinates, followed by orthogonal conjugation, form a
linear equivalence onto physical STF tensors. This makes the all-normal
readout quadratic-form representation exhaustive and linear. The named
information operator and its eigenvalue transport remain separate.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem two_full_frobenius_coordinates_add (v w : Fin 5 → ℝ) :
    twoFullFrobeniusCoordinates (v+w) =
      twoFullFrobeniusCoordinates v + twoFullFrobeniusCoordinates w := by
  funext i
  fin_cases i <;> simp [twoFullFrobeniusCoordinates, Pi.add_apply] <;> ring

theorem stf_matrix_add (q r : Fin 5 → ℝ) :
    stfMatrix (q+r) = stfMatrix q + stfMatrix r := by
  ext i j
  change stfMatrix (q+r) i j = stfMatrix q i j + stfMatrix r i j
  fin_cases i <;> fin_cases j <;>
    simp [stfMatrix, Pi.add_apply] <;> ring

noncomputable def twoFullPhysicalCoordinateTensor
    (E : Tensor3) (hE : E.transpose * E = 1)
    (v : Fin 5 → ℝ) : stfSubspace :=
  rotatePrintedTensor E hE
    ⟨stfMatrix (twoFullFrobeniusCoordinates v),stf_matrix_is_stf _⟩

theorem two_full_physical_coordinate_add (E : Tensor3)
    (hE : E.transpose * E = 1) (v w : Fin 5 → ℝ) :
    twoFullPhysicalCoordinateTensor E hE (v+w) =
      twoFullPhysicalCoordinateTensor E hE v +
        twoFullPhysicalCoordinateTensor E hE w := by
  apply Subtype.ext
  simp [twoFullPhysicalCoordinateTensor, rotatePrintedTensor,
    two_full_frobenius_coordinates_add, stf_matrix_add,
    Matrix.mul_add, Matrix.add_mul]

theorem two_full_frobenius_coordinates_smul (a : ℝ) (v : Fin 5 → ℝ) :
    twoFullFrobeniusCoordinates (a • v) =
      a • twoFullFrobeniusCoordinates v := by
  funext i
  fin_cases i <;>
    simp [twoFullFrobeniusCoordinates, Pi.smul_apply] <;> ring

theorem stf_matrix_smul (a : ℝ) (q : Fin 5 → ℝ) :
    stfMatrix (a • q) = a • stfMatrix q := by
  ext i j
  change stfMatrix (a • q) i j = a * stfMatrix q i j
  fin_cases i <;> fin_cases j <;>
    simp [stfMatrix, Pi.smul_apply] <;> ring

theorem two_full_physical_coordinate_smul (E : Tensor3)
    (hE : E.transpose * E = 1) (a : ℝ) (v : Fin 5 → ℝ) :
    twoFullPhysicalCoordinateTensor E hE (a • v) =
      a • twoFullPhysicalCoordinateTensor E hE v := by
  apply Subtype.ext
  simp [twoFullPhysicalCoordinateTensor, rotatePrintedTensor,
    two_full_frobenius_coordinates_smul, stf_matrix_smul,
    Matrix.mul_smul, Matrix.smul_mul]

noncomputable def twoFullPhysicalCoordinateLinearMap (E : Tensor3)
    (hE : E.transpose * E = 1) :
    (Fin 5 → ℝ) →ₗ[ℝ] stfSubspace where
  toFun := twoFullPhysicalCoordinateTensor E hE
  map_add' := two_full_physical_coordinate_add E hE
  map_smul' := two_full_physical_coordinate_smul E hE

theorem two_full_rotate_stf_injective (E : Tensor3)
    (hE : E.transpose * E = 1) :
    Function.Injective (rotatePrintedTensor E hE) := by
  intro Q R h
  have hmem : E ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hE
  have hEEt : E * E.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem
  have ht := congrArg (fun S : stfSubspace =>
    (rotatePrintedTensor E.transpose hEEt S).val) h
  apply Subtype.ext
  change E.transpose * (E * Q.val * E.transpose) * E =
    E.transpose * (E * R.val * E.transpose) * E at ht
  simp [← Matrix.mul_assoc, hE] at ht
  simpa [Matrix.mul_assoc, hE] using ht

theorem two_full_physical_coordinate_injective (E : Tensor3)
    (hE : E.transpose * E = 1) :
    Function.Injective (twoFullPhysicalCoordinateTensor E hE) := by
  intro v w h
  have hr := two_full_rotate_stf_injective E hE h
  have hraw := congrArg stfCoordinates hr
  simp [stf_coordinates_of_matrix] at hraw
  exact (two_full_frobenius_coordinates_left_inverse v).symm.trans
    (congrArg twoFullFrobeniusInverse hraw |>.trans
      (two_full_frobenius_coordinates_left_inverse w))

noncomputable def twoFullPhysicalCoordinateLinearEquiv (E : Tensor3)
    (hE : E.transpose * E = 1) :
    (Fin 5 → ℝ) ≃ₗ[ℝ] stfSubspace :=
  LinearEquiv.ofBijective (twoFullPhysicalCoordinateLinearMap E hE)
    ⟨two_full_physical_coordinate_injective E hE,
      two_full_rotated_frobenius_stf_surjective E hE⟩

end Continuance.OrbitalQuadrupole
