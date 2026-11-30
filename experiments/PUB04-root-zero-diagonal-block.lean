import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_block_zero_diagonal :
    ∀ i : Fin 16, ∀ j : Fin 240,
      rootRelation (finProdFinEquiv (m := 15) (n := 16)
        (⟨0, by decide⟩, i)) j = 0 ↔
      finProdFinEquiv (m := 15) (n := 16) (⟨0, by decide⟩, i) = j := by
  decide

end Continuance.SourcePairFiltering
