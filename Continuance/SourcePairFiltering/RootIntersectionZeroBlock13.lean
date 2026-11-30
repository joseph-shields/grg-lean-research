import Continuance.SourcePairFiltering.RootIntersectionAlgebra

/-! PUB04 root-zero neighbour intersections, columns 208–223.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
Lean checks all five counts for every column in this block. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_intersection_zero_block_13 :
    ∀ j : Fin 16, ∀ t : Fin 5,
      rootNeighborIntersectionCount 0
        (finProdFinEquiv (m := 15) (n := 16) (⟨13, by decide⟩, j)) t =
      rootIntersectionNumber
        (rootRelation 0
          (finProdFinEquiv (m := 15) (n := 16)
            (⟨13, by decide⟩, j))) t := by
  decide

end Continuance.SourcePairFiltering
