import Continuance.SourcePairFiltering.RootFirstTable
import Continuance.SourcePairFiltering.RootProjectorEntries
import Continuance.SourcePairFiltering.RootCoordinateSpectral

/-!
# PUB04 level-28 table projector

The source's first nonconstant table row is the doubled-root Gram kernel.
Its idempotence and level-28 graph action follow from the verified
coordinate Gram and neighbour-sum identities.
-/

namespace Continuance.SourcePairFiltering

noncomputable def rootCoordinateMatrix : Matrix (Fin 240) (Fin 8) ℝ :=
  fun i t => rootCoord i t

theorem root_first_coefficient_real (s : Fin 5) :
    rootClassCoefficient 1 s = (rootFirstCoefficientInt s : ℝ) := by
  fin_cases s <;> norm_num [rootClassCoefficient, rootFirstCoefficientInt]

theorem root_table_one_dot (i j : Fin 240) :
    rootTableProjector 1 i j = (rootDot i j : ℝ) / 240 := by
  have h := root_first_coefficient_dot i j
  simp only [rootTableProjector, root_first_coefficient_real]
  rw [h]

theorem root_coordinate_matrix_gram :
    rootCoordinateMatrix.transpose * rootCoordinateMatrix =
      (240 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rootCoordinateMatrix,
    Matrix.smul_apply]
  have h := root_coordinate_gram s t
  simpa [rootCoordinateVector, Matrix.one_apply, Pi.smul_apply] using h

theorem root_table_one_factorization :
    rootTableProjector 1 =
      (1 / 240 : ℝ) •
        (rootCoordinateMatrix * rootCoordinateMatrix.transpose) := by
  ext i j
  rw [root_table_one_dot]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rootCoordinateMatrix, smul_eq_mul]
  unfold rootDot
  push_cast
  ring

theorem root_table_one_idempotent :
    rootTableProjector 1 * rootTableProjector 1 = rootTableProjector 1 := by
  rw [root_table_one_factorization]
  calc
    ((1 / 240 : ℝ) •
        (rootCoordinateMatrix * rootCoordinateMatrix.transpose)) *
        ((1 / 240 : ℝ) •
          (rootCoordinateMatrix * rootCoordinateMatrix.transpose)) =
        ((1 / 240 : ℝ) * (1 / 240 : ℝ)) •
          (rootCoordinateMatrix *
            (rootCoordinateMatrix.transpose * rootCoordinateMatrix) *
              rootCoordinateMatrix.transpose) := by
                simp [smul_smul, Matrix.mul_assoc]
    _ = (1 / 240 : ℝ) •
          (rootCoordinateMatrix * rootCoordinateMatrix.transpose) := by
            rw [root_coordinate_matrix_gram]
            simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem root_adjacency_coordinate_matrix_eigen :
    rootAdjacency * rootCoordinateMatrix =
      (28 : ℝ) • rootCoordinateMatrix := by
  ext i t
  have h := congrFun (root_adjacency_coordinate_eigen t) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, rootCoordinateMatrix,
    rootCoordinateVector] using h

theorem root_adjacency_table_one_eigen :
    rootAdjacency * rootTableProjector 1 =
      (28 : ℝ) • rootTableProjector 1 := by
  rw [root_table_one_factorization]
  calc
    rootAdjacency * ((1 / 240 : ℝ) •
        (rootCoordinateMatrix * rootCoordinateMatrix.transpose)) =
        (1 / 240 : ℝ) •
          ((rootAdjacency * rootCoordinateMatrix) *
            rootCoordinateMatrix.transpose) := by
              simp [Matrix.mul_assoc]
    _ = (28 : ℝ) • ((1 / 240 : ℝ) •
          (rootCoordinateMatrix * rootCoordinateMatrix.transpose)) := by
            rw [root_adjacency_coordinate_matrix_eigen]
            simp [Matrix.smul_mul, smul_smul, mul_comm]

theorem root_laplacian_table_one_eigen :
    rootGraphLaplacian * rootTableProjector 1 =
      (28 : ℝ) • rootTableProjector 1 := by
  calc
    rootGraphLaplacian * rootTableProjector 1 =
        (56 : ℝ) • rootTableProjector 1 -
          rootAdjacency * rootTableProjector 1 := by
            simp [rootGraphLaplacian, Matrix.sub_mul]
    _ = (56 : ℝ) • rootTableProjector 1 -
          (28 : ℝ) • rootTableProjector 1 := by
            rw [root_adjacency_table_one_eigen]
    _ = (28 : ℝ) • rootTableProjector 1 := by
          rw [← sub_smul]
          norm_num

end Continuance.SourcePairFiltering
