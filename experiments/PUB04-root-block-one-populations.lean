import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_block_one_populations :
    ∀ i : Fin 16, ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (finProdFinEquiv (m := 15) (n := 16) (⟨1, by decide⟩, i)) j = s)).card =
        rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
