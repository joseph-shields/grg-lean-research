import Continuance.SourcePairFiltering.RootGeometry
import Continuance.SourcePairFiltering.RootFirstCoefficient
import Mathlib.Logic.Equiv.Fin.Basic

/-! PUB04 level-28 coefficient row, root rows 160–175.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
Lean checks the complete 16-by-240 identity with its kernel. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_first_table_block_10 :
    ∀ i : Fin 16, ∀ j : Fin 240,
      rootDot (finProdFinEquiv (m := 15) (n := 16)
        (⟨10, by decide⟩, i)) j =
        rootFirstCoefficientInt (rootRelation
          (finProdFinEquiv (m := 15) (n := 16)
            (⟨10, by decide⟩, i)) j) := by
  decide

end Continuance.SourcePairFiltering
