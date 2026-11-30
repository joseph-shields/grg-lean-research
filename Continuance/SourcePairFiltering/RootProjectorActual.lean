import Continuance.SourcePairFiltering.RootReflectionOrbit
import Continuance.SourcePairFiltering.RootProjectorConditional

/-!
# Actual PUB04 five-class projectors

The source-bound reflection orbit establishes the five-class intersection
table for every pair of the supplied roots. This removes the explicit
regularity premise from the finite table projector deductions.
-/

namespace Continuance.SourcePairFiltering

def rootLaplacianEigenvalue : Fin 5 → ℝ := ![0, 28, 48, 58, 60]

theorem root_laplacian_eigenvalue_sub_adjacency (l : Fin 5) :
    rootLaplacianEigenvalue l = 56 - rootAdjacencyEigenvalue l := by
  fin_cases l <;> norm_num [rootLaplacianEigenvalue, rootAdjacencyEigenvalue]

theorem root_adjacency_table_eigen (l : Fin 5) :
    rootAdjacency * rootTableProjector l =
      rootAdjacencyEigenvalue l • rootTableProjector l :=
  root_adjacency_table_eigen_of_intersections root_intersection_regular l

theorem root_table_pairwise_zero (l m : Fin 5) (hne : l ≠ m) :
    rootTableProjector l * rootTableProjector m = 0 :=
  root_table_pairwise_zero_of_intersections root_intersection_regular l m hne

theorem root_table_idempotent (l : Fin 5) :
    rootTableProjector l * rootTableProjector l = rootTableProjector l :=
  root_table_idempotent_of_intersections root_intersection_regular l

theorem root_table_projector_orthogonal (l m : Fin 5) :
    rootTableProjector l * rootTableProjector m =
      if l = m then rootTableProjector l else 0 := by
  by_cases h : l = m
  · subst m
    simpa using root_table_idempotent l
  · simpa [h] using root_table_pairwise_zero l m h

theorem root_laplacian_table_eigen (l : Fin 5) :
    rootGraphLaplacian * rootTableProjector l =
      rootLaplacianEigenvalue l • rootTableProjector l := by
  calc
    rootGraphLaplacian * rootTableProjector l =
        (56 : ℝ) • rootTableProjector l -
          rootAdjacency * rootTableProjector l := by
            simp [rootGraphLaplacian, Matrix.sub_mul]
    _ = (56 : ℝ) • rootTableProjector l -
          rootAdjacencyEigenvalue l • rootTableProjector l := by
            rw [root_adjacency_table_eigen]
    _ = rootLaplacianEigenvalue l • rootTableProjector l := by
          rw [← sub_smul, root_laplacian_eigenvalue_sub_adjacency]

theorem root_laplacian_projector_expansion :
    rootGraphLaplacian =
      ∑ l : Fin 5, rootLaplacianEigenvalue l • rootTableProjector l := by
  calc
    rootGraphLaplacian = rootGraphLaplacian *
        (∑ l : Fin 5, rootTableProjector l) := by
          rw [root_table_projector_complete, mul_one]
    _ = ∑ l : Fin 5, rootGraphLaplacian * rootTableProjector l := by
          rw [Matrix.mul_sum]
    _ = ∑ l : Fin 5,
          rootLaplacianEigenvalue l • rootTableProjector l := by
          simp_rw [root_laplacian_table_eigen]

/-- Proposition 4.1 instantiated on the supplied 240-root relation. -/
theorem root_class_preparation_and_exact_inverse
    (probability : Fin 5 → ℝ)
    (probability_nonnegative : ∀ s, 0 ≤ probability s)
    (probability_normalized : ∑ s, probability s = 1)
    (spectral : Fin 5 → ℝ) :
    ((∀ i j : Fin 240, 0 ≤ classPreparation rootRelation rootClassPopulation
      probability i j) ∧
     (∀ i : Fin 240, (∑ j, classPreparation rootRelation rootClassPopulation
      probability i j) = 1 / (240 : ℝ)) ∧
     (∀ j : Fin 240, (∑ i, classPreparation rootRelation rootClassPopulation
      probability i j) = 1 / (240 : ℝ)) ∧
     (∑ i : Fin 240, ∑ j : Fin 240,
       classPreparation rootRelation rootClassPopulation probability i j) = 1) ∧
    (∀ l, (∑ s, classInverseWeight rootClassWeight rootSectorRank
      rootClassCoefficient l s *
        classResponse rootClassCoefficient spectral s) = spectral l) ∧
    weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient *
      (weightedClassTransform rootClassWeight rootSectorRank
        rootClassCoefficient).transpose = 1 ∧
    (weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient).mulVec
        (fun s => Real.sqrt (rootClassWeight s) *
          classResponse rootClassCoefficient spectral s) =
      (fun l => Real.sqrt (rootSectorRank l) * spectral l) := by
  simpa using class_preparation_and_exact_inverse rootRelation
    (fun i s => root_all_row_populations i s)
    (fun j s => root_all_column_populations j s)
    probability probability_nonnegative probability_normalized spectral

end Continuance.SourcePairFiltering
