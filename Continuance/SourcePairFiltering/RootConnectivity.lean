import Continuance.SourcePairFiltering.RootGeometryBridge

/-!
# PUB04 root-graph connectivity certificate

Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The parent and distance arrays are proof-search data. Lean checks every
parent step against the actual decoded root relation before using them.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootDistanceCodes : Array Nat := #[
  0, 2, 2, 3, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2,
  1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2,
  1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2,
  1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
]

def rootParentCodes : Array Nat := #[
  0, 4, 28, 30, 0, 0, 28, 29, 0, 0, 32, 33, 0, 0, 36, 37,
  0, 0, 40, 41, 0, 0, 44, 45, 0, 0, 48, 49, 0, 0, 4, 5,
  0, 0, 8, 9, 0, 0, 12, 13, 0, 0, 16, 17, 0, 0, 20, 21,
  0, 0, 24, 25, 4, 4, 5, 5, 4, 4, 5, 5, 4, 4, 5, 5,
  4, 4, 5, 5, 4, 4, 5, 5, 8, 8, 9, 9, 8, 8, 9, 9,
  8, 8, 9, 9, 8, 8, 9, 9, 12, 12, 13, 13, 12, 12, 13, 13,
  12, 12, 13, 13, 16, 16, 17, 17, 16, 16, 17, 17, 20, 20, 21, 21,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28,
  29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29,
  112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127,
  128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143
]

def rootDistance (i : Fin 240) : Nat := rootDistanceCodes[i.val]!

theorem root_parent_code_in_bounds :
    ∀ i : Fin 240, rootParentCodes[i.val]! < 240 := by decide

def rootParent (i : Fin 240) : Fin 240 :=
  ⟨rootParentCodes[i.val]!, root_parent_code_in_bounds i⟩

theorem root_distance_zero_only :
    ∀ i : Fin 240, rootDistance i = 0 → i = 0 := by decide

theorem root_parent_step :
    ∀ i : Fin 240, i ≠ 0 →
      rootDistance (rootParent i) < rootDistance i ∧
      rootRelation i (rootParent i) = 1 := by decide

end Continuance.SourcePairFiltering
