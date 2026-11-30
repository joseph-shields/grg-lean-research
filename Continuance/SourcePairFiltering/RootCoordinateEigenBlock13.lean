import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! PUB04 adjacency action on eight doubled-coordinate functions,
root rows 208–223.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
Lean's kernel checks the integer neighbour sums. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_coordinate_eigen_block_13 :
    ∀ i : Fin 16, ∀ t : Fin 8,
      (∑ k : Fin 240, if rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (⟨13, by decide⟩, i)) k = 1
        then rootCoord k t else 0) =
        28 * rootCoord
          (finProdFinEquiv (m := 15) (n := 16) (⟨13, by decide⟩, i)) t := by
  decide

end Continuance.SourcePairFiltering
