import Continuance.SourcePairFiltering.RootIntersectionAlgebra

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_intersection_first_sixteen :
    ∀ j : Fin 16, ∀ t : Fin 5,
      rootNeighborIntersectionCount 0
        (Fin.castLE (by decide : 16 ≤ 240) j) t =
      rootIntersectionNumber
        (rootRelation 0 (Fin.castLE (by decide : 16 ≤ 240) j)) t := by
  decide

end Continuance.SourcePairFiltering
