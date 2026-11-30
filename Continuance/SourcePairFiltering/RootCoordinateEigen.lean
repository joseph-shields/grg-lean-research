import Continuance.SourcePairFiltering.RootCoordinateEigenBlock00
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock01
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock02
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock03
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock04
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock05
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock06
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock07
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock08
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock09
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock10
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock11
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock12
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock13
import Continuance.SourcePairFiltering.RootCoordinateEigenBlock14
import Mathlib.Tactic.FinCases

/-! All supplied root coordinates satisfy the exact adjacency action. -/

namespace Continuance.SourcePairFiltering

theorem root_coordinate_neighbor_sum (i : Fin 240) (t : Fin 8) :
    (∑ k : Fin 240, if rootRelation i k = 1 then rootCoord k t else 0) =
      28 * rootCoord i t := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      (∑ j : Fin 240, if rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (b, k)) j = 1
        then rootCoord j t else 0) =
        28 * rootCoord (finProdFinEquiv (m := 15) (n := 16) (b, k)) t := by
    intro b
    fin_cases b
    · exact fun k => root_coordinate_eigen_block_0 k t
    · exact fun k => root_coordinate_eigen_block_1 k t
    · exact fun k => root_coordinate_eigen_block_2 k t
    · exact fun k => root_coordinate_eigen_block_3 k t
    · exact fun k => root_coordinate_eigen_block_4 k t
    · exact fun k => root_coordinate_eigen_block_5 k t
    · exact fun k => root_coordinate_eigen_block_6 k t
    · exact fun k => root_coordinate_eigen_block_7 k t
    · exact fun k => root_coordinate_eigen_block_8 k t
    · exact fun k => root_coordinate_eigen_block_9 k t
    · exact fun k => root_coordinate_eigen_block_10 k t
    · exact fun k => root_coordinate_eigen_block_11 k t
    · exact fun k => root_coordinate_eigen_block_12 k t
    · exact fun k => root_coordinate_eigen_block_13 k t
    · exact fun k => root_coordinate_eigen_block_14 k t
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi] using blocks b k

end Continuance.SourcePairFiltering
