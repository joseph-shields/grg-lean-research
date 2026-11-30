import Continuance.SourcePairFiltering.RootGeometry
import Continuance.SourcePairFiltering.ClassInverse

/-!
# First source-root row and class-population binding

The complete row/column regularity and graph-projector table remain
open. This module ties the kernel-checked first-row data to the exact
population vector already used by the paper's five-class algebra.
-/

namespace Continuance.SourcePairFiltering

theorem root_geometry_population_matches_class_table :
    rootGeometryPopulation = rootClassPopulation := by
  have h : ∀ s : Fin 5,
      rootGeometryPopulation s = rootClassPopulation s := by decide
  exact funext h

theorem root_row_zero_class_counts (s : Fin 5) :
    (Finset.univ.filter (fun j : Fin 240 => rootRelation 0 j = s)).card =
      rootClassPopulation s := by
  simpa only [← root_geometry_population_matches_class_table] using
    root_row_zero_populations s

/-- The doubled-coordinate inner product is symmetric. -/
theorem root_dot_comm (i j : Fin 240) : rootDot i j = rootDot j i := by
  unfold rootDot
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- The five-class relation respects exchange of its root labels. -/
theorem root_relation_comm (i j : Fin 240) :
    rootRelation i j = rootRelation j i := by
  unfold rootRelation
  rw [root_dot_comm]

/-- Symmetry turns the accepted first-row count into an exact
first-column count for every relation class. -/
theorem root_column_zero_class_counts (s : Fin 5) :
    (Finset.univ.filter (fun i : Fin 240 => rootRelation i 0 = s)).card =
      rootClassPopulation s := by
  have sets_equal :
      (Finset.univ.filter (fun i : Fin 240 => rootRelation i 0 = s)) =
        Finset.univ.filter (fun j : Fin 240 => rootRelation 0 j = s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [root_relation_comm]
  rw [sets_equal]
  exact root_row_zero_class_counts s

/-- The actual source graph joins roots whose inner product is one. -/
def rootAdjacency : Matrix (Fin 240) (Fin 240) ℝ :=
  fun i j => if rootRelation i j = 1 then 1 else 0

theorem root_adjacency_nonnegative (i j : Fin 240) :
    0 ≤ rootAdjacency i j := by
  unfold rootAdjacency
  split <;> norm_num

theorem root_adjacency_symmetric :
    rootAdjacency.transpose = rootAdjacency := by
  ext i j
  simp only [Matrix.transpose_apply, rootAdjacency]
  rw [root_relation_comm]

/-- The accepted row-zero certificate gives degree 56 at root zero. -/
theorem root_adjacency_row_zero_degree :
    (∑ j, rootAdjacency 0 j) = 56 := by
  have h := root_row_zero_class_counts (1 : Fin 5)
  calc
    (∑ j, rootAdjacency 0 j) =
        ∑ j, if rootRelation 0 j = (1 : Fin 5) then (1 : ℝ) else 0 := rfl
    _ = ((Finset.univ.filter (fun j : Fin 240 =>
          rootRelation 0 j = 1)).card : ℝ) := by
      exact Finset.sum_boole _ _
    _ = 56 := by
      rw [h]
      rfl

end Continuance.SourcePairFiltering
