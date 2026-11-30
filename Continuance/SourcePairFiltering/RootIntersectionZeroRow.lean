import Continuance.SourcePairFiltering.RootIntersectionZeroBlock00
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock01
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock02
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock03
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock04
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock05
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock06
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock07
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock08
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock09
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock10
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock11
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock12
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock13
import Continuance.SourcePairFiltering.RootIntersectionZeroBlock14
import Mathlib.Tactic.FinCases

/-! All five neighbour-intersection counts at source root zero. -/

namespace Continuance.SourcePairFiltering

theorem root_intersection_zero_row (j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount 0 j t =
      rootIntersectionNumber (rootRelation 0 j) t := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      rootNeighborIntersectionCount 0
        (finProdFinEquiv (m := 15) (n := 16) (b, k)) t =
      rootIntersectionNumber
        (rootRelation 0
          (finProdFinEquiv (m := 15) (n := 16) (b, k))) t := by
    intro b
    fin_cases b
    · exact fun k => root_intersection_zero_block_0 k t
    · exact fun k => root_intersection_zero_block_1 k t
    · exact fun k => root_intersection_zero_block_2 k t
    · exact fun k => root_intersection_zero_block_3 k t
    · exact fun k => root_intersection_zero_block_4 k t
    · exact fun k => root_intersection_zero_block_5 k t
    · exact fun k => root_intersection_zero_block_6 k t
    · exact fun k => root_intersection_zero_block_7 k t
    · exact fun k => root_intersection_zero_block_8 k t
    · exact fun k => root_intersection_zero_block_9 k t
    · exact fun k => root_intersection_zero_block_10 k t
    · exact fun k => root_intersection_zero_block_11 k t
    · exact fun k => root_intersection_zero_block_12 k t
    · exact fun k => root_intersection_zero_block_13 k t
    · exact fun k => root_intersection_zero_block_14 k t
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm j
  have hj : finProdFinEquiv (m := 15) (n := 16) p = j :=
    Equiv.apply_symm_apply _ j
  rcases p with ⟨b, k⟩
  simpa only [hj] using blocks b k

end Continuance.SourcePairFiltering
