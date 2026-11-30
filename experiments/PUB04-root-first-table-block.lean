import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootFirstCoefficientInt : Fin 5 → Int := ![8, 4, 0, -4, -8]

theorem root_first_table_block_zero :
    ∀ i : Fin 16, ∀ j : Fin 240,
      rootDot (finProdFinEquiv (m := 15) (n := 16)
        (⟨0, by decide⟩, i)) j =
        rootFirstCoefficientInt (rootRelation
          (finProdFinEquiv (m := 15) (n := 16)
            (⟨0, by decide⟩, i)) j) := by
  decide

end Continuance.SourcePairFiltering
