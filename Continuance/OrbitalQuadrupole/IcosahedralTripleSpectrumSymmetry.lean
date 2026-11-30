import Continuance.OrbitalQuadrupole.IcosahedralTripleSpectrum

/-!
# PUB06 supplement: spectrum under source-axis symmetries

The cyclic spatial-coordinate relabeling and the z-coordinate sign flip act
on the five unnormalized STF coordinates by explicit invertible matrices.
Both preserve the Frobenius Gram matrix and conjugate each actual plane
information matrix to its relabeled plane. This gives characteristic-
determinant transport without assuming an unproved symmetry classification.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option linter.unnecessarySeqFocus false

noncomputable def icoCycleCoordinateMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(-1:ℝ),-1,0,0,0],
    ![1,0,0,0,0],
    ![0,0,0,1,0],
    ![0,0,0,0,1],
    ![0,0,1,0,0]]

noncomputable def icoFlipCoordinateMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(1:ℝ),0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,-1,0],
    ![0,0,0,0,-1]]

theorem ico_cycle_coordinate_matrix_apply (q : Fin 5 → ℝ) :
    icoCycleCoordinateMatrix *ᵥ q = icoCycleCoordinates q := by
  ext a
  fin_cases a <;>
    simp [icoCycleCoordinateMatrix, icoCycleCoordinates,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem ico_flip_coordinate_matrix_apply (q : Fin 5 → ℝ) :
    icoFlipCoordinateMatrix *ᵥ q = icoFlipZCoordinates q := by
  ext a
  fin_cases a <;>
    simp [icoFlipCoordinateMatrix, icoFlipZCoordinates,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem ico_cycle_coordinate_matrix_det :
    icoCycleCoordinateMatrix.det = 1 := by
  rw [Matrix.det_succ_row_zero (n := 4) icoCycleCoordinateMatrix]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  norm_num [icoCycleCoordinateMatrix]

theorem ico_flip_coordinate_matrix_det :
    icoFlipCoordinateMatrix.det = 1 := by
  rw [Matrix.det_succ_row_zero (n := 4) icoFlipCoordinateMatrix]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  norm_num [icoFlipCoordinateMatrix]

theorem ico_cycle_frobenius_congruence :
    icoCycleCoordinateMatrixᵀ * icoFrobeniusGram *
      icoCycleCoordinateMatrix = icoFrobeniusGram := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num [icoCycleCoordinateMatrix, icoFrobeniusGram]

theorem ico_flip_frobenius_congruence :
    icoFlipCoordinateMatrixᵀ * icoFrobeniusGram *
      icoFlipCoordinateMatrix = icoFrobeniusGram := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] <;>
    norm_num [icoFlipCoordinateMatrix, icoFrobeniusGram]

theorem ico_cycle_plane_information_congruence (i : Fin 6) :
    icoPlaneInfoMatrix (icoCycleIndex i) =
      icoCycleCoordinateMatrixᵀ * icoPlaneInfoMatrix i *
        icoCycleCoordinateMatrix := by
  fin_cases i
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_succ] <;>
      norm_num [icoCycleIndex, icoCycleCoordinateMatrix,
        icoPlaneInfoMatrix, icoFirstCoefficient,
        icoTangentCoefficient] <;>
      ring_nf

theorem ico_flip_plane_information_congruence (i : Fin 6) :
    icoPlaneInfoMatrix (icoFlipZIndex i) =
      icoFlipCoordinateMatrixᵀ * icoPlaneInfoMatrix i *
        icoFlipCoordinateMatrix := by
  fin_cases i
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_succ] <;>
      norm_num [icoFlipZIndex, icoFlipCoordinateMatrix,
        icoPlaneInfoMatrix, icoFirstCoefficient,
        icoTangentCoefficient]

theorem ico_cycle_three_information_congruence (i j k : Fin 6) :
    icoThreeInformation (icoCycleIndex i) (icoCycleIndex j)
      (icoCycleIndex k) =
      icoCycleCoordinateMatrixᵀ * icoThreeInformation i j k *
        icoCycleCoordinateMatrix := by
  simp only [icoThreeInformation,
    ico_cycle_plane_information_congruence]
  simp only [Matrix.mul_add, Matrix.add_mul]

theorem ico_flip_three_information_congruence (i j k : Fin 6) :
    icoThreeInformation (icoFlipZIndex i) (icoFlipZIndex j)
      (icoFlipZIndex k) =
      icoFlipCoordinateMatrixᵀ * icoThreeInformation i j k *
        icoFlipCoordinateMatrix := by
  simp only [icoThreeInformation,
    ico_flip_plane_information_congruence]
  simp only [Matrix.mul_add, Matrix.add_mul]

end Continuance.OrbitalQuadrupole
