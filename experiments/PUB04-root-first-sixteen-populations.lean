import Continuance.SourcePairFiltering.RootGeometry

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_first_sixteen_populations :
    ∀ i : Fin 16, ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (Fin.castLE (by decide : 16 ≤ 240) i) j = s)).card =
        rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
