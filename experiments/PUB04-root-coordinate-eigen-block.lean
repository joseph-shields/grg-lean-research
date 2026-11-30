import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_coordinate_eigen_block_zero :
    ∀ i : Fin 16, ∀ t : Fin 8,
      (∑ k : Fin 240, if rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (⟨0, by decide⟩, i)) k = 1
        then rootCoord k t else 0) =
        28 * rootCoord
          (finProdFinEquiv (m := 15) (n := 16) (⟨0, by decide⟩, i)) t := by
  decide

end Continuance.SourcePairFiltering
