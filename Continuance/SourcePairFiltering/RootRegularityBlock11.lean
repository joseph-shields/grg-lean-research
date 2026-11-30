import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source-bound PUB04 root relation counts, rows 176–191.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The generator selects blocks; Lean's kernel checks all five counts in each row. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_block_11_populations :
    ∀ i : Fin 16, ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (finProdFinEquiv (m := 15) (n := 16)
          (⟨11, by decide⟩, i)) j = s)).card =
        rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
