import Continuance.SourcePairFiltering.RootFirstProjector

/-!
# PUB04 five-class neighbour-intersection bridge

The numeric five-by-five table is exact. The all-pairs identification of its
entries with the supplied root graph is established downstream in
`RootReflectionOrbit.lean`. Under that explicit premise, this module gives
every printed matrix its stated adjacency eigenvalue.
-/

namespace Continuance.SourcePairFiltering

def rootIntersectionNumber : Fin 5 → Fin 5 → Nat :=
  ![![0, 56, 0, 0, 0],
    ![1, 27, 27, 1, 0],
    ![0, 12, 32, 12, 0],
    ![0, 1, 27, 27, 1],
    ![0, 0, 0, 56, 0]]

def rootAdjacencyEigenvalue : Fin 5 → ℝ := ![56, 28, 8, -2, -4]

def rootNeighborIntersectionCount (i j : Fin 240) (t : Fin 5) : Nat :=
  (Finset.univ.filter (fun k : Fin 240 =>
    rootRelation k j = t ∧ rootRelation i k = 1)).card

def RootIntersectionRegular : Prop :=
  ∀ i j t, rootNeighborIntersectionCount i j t =
    rootIntersectionNumber (rootRelation i j) t

theorem root_intersection_table_eigen_arithmetic (l s : Fin 5) :
    (∑ t, (rootIntersectionNumber s t : ℝ) *
      rootClassCoefficient l t) =
      rootAdjacencyEigenvalue l * rootClassCoefficient l s := by
  fin_cases l <;> fin_cases s <;>
    norm_num [rootIntersectionNumber, rootAdjacencyEigenvalue,
      rootClassCoefficient, Fin.sum_univ_five]

theorem root_adjacency_table_eigen_of_intersections
    (regular : RootIntersectionRegular) (l : Fin 5) :
    rootAdjacency * rootTableProjector l =
      rootAdjacencyEigenvalue l • rootTableProjector l := by
  ext i j
  have fiber (t : Fin 5) :
      (∑ k ∈ Finset.univ with rootRelation k j = t,
        rootAdjacency i k * rootTableProjector l k j) =
        (rootIntersectionNumber (rootRelation i j) t : ℝ) *
          rootClassCoefficient l t / 240 := by
    calc
      (∑ k ∈ Finset.univ with rootRelation k j = t,
          rootAdjacency i k * rootTableProjector l k j) =
          (∑ k ∈ Finset.univ with rootRelation k j = t,
            rootAdjacency i k) * (rootClassCoefficient l t / 240) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k hk
              rw [rootTableProjector, (Finset.mem_filter.mp hk).2]
      _ = (rootNeighborIntersectionCount i j t : ℝ) *
          (rootClassCoefficient l t / 240) := by
            unfold rootNeighborIntersectionCount
            simp only [rootAdjacency]
            rw [Finset.sum_boole]
            simp only [Finset.filter_filter]
      _ = (rootIntersectionNumber (rootRelation i j) t : ℝ) *
          rootClassCoefficient l t / 240 := by
            rw [regular i j t]
            ring
  calc
    (rootAdjacency * rootTableProjector l) i j =
        ∑ t, ∑ k ∈ Finset.univ with rootRelation k j = t,
          rootAdjacency i k * rootTableProjector l k j := by
            rw [Matrix.mul_apply]
            symm
            exact Finset.sum_fiberwise Finset.univ (fun k => rootRelation k j)
              (fun k => rootAdjacency i k * rootTableProjector l k j)
    _ = ∑ t, (rootIntersectionNumber (rootRelation i j) t : ℝ) *
          rootClassCoefficient l t / 240 := by simp_rw [fiber]
    _ = (∑ t, (rootIntersectionNumber (rootRelation i j) t : ℝ) *
          rootClassCoefficient l t) / 240 := by rw [Finset.sum_div]
    _ = rootAdjacencyEigenvalue l *
          rootClassCoefficient l (rootRelation i j) / 240 := by
            rw [root_intersection_table_eigen_arithmetic]
    _ = (rootAdjacencyEigenvalue l • rootTableProjector l) i j := by
          simp only [Matrix.smul_apply, smul_eq_mul,
            rootTableProjector]
          ring

end Continuance.SourcePairFiltering
