import Continuance.SourcePairFiltering.RootIntersectionAlgebra

/-!
# PUB04 projector algebra from the five-class graph action

The uniform neighbour-intersection premise is discharged downstream by
`RootReflectionOrbit.lean`. This module isolates the finite numeric action
and matrix deduction.
-/

namespace Continuance.SourcePairFiltering

theorem root_adjacency_eigenvalue_injective :
    Function.Injective rootAdjacencyEigenvalue := by
  intro l m h
  fin_cases l <;> fin_cases m <;>
    first | rfl | norm_num [rootAdjacencyEigenvalue] at h

theorem root_table_commutes_adjacency_of_intersections
    (regular : RootIntersectionRegular) (l : Fin 5) :
    rootTableProjector l * rootAdjacency =
      rootAdjacency * rootTableProjector l := by
  have h := congrArg Matrix.transpose
    (root_adjacency_table_eigen_of_intersections regular l)
  calc
    rootTableProjector l * rootAdjacency =
        rootAdjacencyEigenvalue l • rootTableProjector l := by
          simpa [Matrix.transpose_mul, root_adjacency_symmetric,
            root_table_projector_symmetric] using h
    _ = rootAdjacency * rootTableProjector l :=
      (root_adjacency_table_eigen_of_intersections regular l).symm

theorem root_table_pairwise_zero_of_intersections
    (regular : RootIntersectionRegular) (l m : Fin 5) (hne : l ≠ m) :
    rootTableProjector l * rootTableProjector m = 0 := by
  let product := rootTableProjector l * rootTableProjector m
  have hl : rootAdjacency * product =
      rootAdjacencyEigenvalue l • product := by
    dsimp [product]
    rw [← Matrix.mul_assoc,
      root_adjacency_table_eigen_of_intersections regular l,
      Matrix.smul_mul]
  have hm : rootAdjacency * product =
      rootAdjacencyEigenvalue m • product := by
    dsimp [product]
    calc
      rootAdjacency * (rootTableProjector l * rootTableProjector m) =
          (rootAdjacency * rootTableProjector l) * rootTableProjector m := by
            rw [Matrix.mul_assoc]
      _ = (rootTableProjector l * rootAdjacency) * rootTableProjector m := by
            rw [root_table_commutes_adjacency_of_intersections regular l]
      _ = rootTableProjector l * (rootAdjacency * rootTableProjector m) := by
            rw [Matrix.mul_assoc]
      _ = rootAdjacencyEigenvalue m •
            (rootTableProjector l * rootTableProjector m) := by
            rw [root_adjacency_table_eigen_of_intersections regular m,
              Matrix.mul_smul]
  have heq : rootAdjacencyEigenvalue l • product =
      rootAdjacencyEigenvalue m • product := hl.symm.trans hm
  have hμ : rootAdjacencyEigenvalue l ≠ rootAdjacencyEigenvalue m :=
    fun h => hne (root_adjacency_eigenvalue_injective h)
  ext i j
  have hij := congrArg (fun a : Matrix (Fin 240) (Fin 240) ℝ => a i j) heq
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  have hz : (rootAdjacencyEigenvalue l - rootAdjacencyEigenvalue m) *
      product i j = 0 := by nlinarith [hij]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hμ)

theorem root_table_idempotent_of_intersections
    (regular : RootIntersectionRegular) (l : Fin 5) :
    rootTableProjector l * rootTableProjector l = rootTableProjector l := by
  have hsum :
      (∑ m : Fin 5, rootTableProjector l * rootTableProjector m) =
        rootTableProjector l * rootTableProjector l := by
    apply Finset.sum_eq_single l
    · intro m _ hm
      exact root_table_pairwise_zero_of_intersections regular l m (Ne.symm hm)
    · simp
  calc
    rootTableProjector l * rootTableProjector l =
        ∑ m : Fin 5, rootTableProjector l * rootTableProjector m := hsum.symm
    _ = rootTableProjector l * (∑ m, rootTableProjector m) := by
          rw [Matrix.mul_sum]
    _ = rootTableProjector l := by
          rw [root_table_projector_complete, mul_one]

end Continuance.SourcePairFiltering
