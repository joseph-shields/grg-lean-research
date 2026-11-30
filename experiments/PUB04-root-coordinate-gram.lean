import Continuance.SourcePairFiltering.RootGeometry

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_coordinate_gram_experiment :
    ∀ s t : Fin 8,
      (∑ i : Fin 240, rootCoord i s * rootCoord i t) =
        if s = t then 240 else 0 := by
  decide

end Continuance.SourcePairFiltering
