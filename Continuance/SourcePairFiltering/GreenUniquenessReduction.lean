import Continuance.SourcePairFiltering.GreenMatrixSpatialSource
import Mathlib.Tactic

/-!
# PUB04: spectral reduction of the uniqueness question

The five projectors resolve every matrix field on the actual 240-root graph.
Projecting the homogeneous matrix operator gives five scalar-coefficient
operators. These are finite-dimensional algebraic facts; a theorem that a
decaying solution of each scalar spatial equation vanishes is still required
for the unrestricted uniqueness clause of Proposition 2.1.
-/

namespace Continuance.SourcePairFiltering

private abbrev RootMatrix := Matrix (Fin 240) (Fin 240) ℝ

/-- The actual projector is an eigenprojector when multiplied on the left. -/
theorem root_projector_left_laplacian_eigen (l : Fin 5) :
    rootTableProjector l * rootGraphLaplacian =
      rootLaplacianEigenvalue l • rootTableProjector l := by
  rw [root_laplacian_projector_expansion, Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, root_table_projector_orthogonal]
  simp [Finset.mem_univ]

/-- Projection of the matrix operator onto one concrete graph sector. -/
theorem root_projector_homogeneous_operator
    (mu eta : ℝ) (l : Fin 5) (field laplacianField : RootMatrix) :
    rootTableProjector l *
        (((1 : RootMatrix) + eta • rootGraphLaplacian) * (-laplacianField) +
          mu ^ 2 • (rootGraphLaplacian * field)) =
      (1 + eta * rootLaplacianEigenvalue l) •
          (rootTableProjector l * (-laplacianField)) +
        (mu ^ 2 * rootLaplacianEigenvalue l) •
          (rootTableProjector l * field) := by
  simp only [Matrix.mul_add, Matrix.add_mul, one_mul, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, Matrix.mul_smul,
    root_projector_left_laplacian_eigen, smul_smul]
  simp only [smul_mul_assoc, smul_smul, add_smul, one_smul]

/-- If every projected difference vanishes, completeness forces the whole
matrix difference to vanish at every spatial point. -/
theorem root_matrix_eq_zero_of_projected_eq_zero
    {E : Type*} (difference : E → RootMatrix)
    (hprojected : ∀ (l : Fin 5) (x : E),
      rootTableProjector l * difference x = 0) :
    ∀ x, difference x = 0 := by
  intro x
  calc
    difference x = (∑ l : Fin 5, rootTableProjector l) * difference x := by
      rw [root_table_projector_complete, one_mul]
    _ = ∑ l : Fin 5, rootTableProjector l * difference x := by
      rw [Finset.sum_mul]
    _ = 0 := by simp [hprojected]

end Continuance.SourcePairFiltering
