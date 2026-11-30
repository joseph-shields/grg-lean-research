import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 5, source root index 167.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray5 : Array Nat := #[
  0, 152, 199, 3, 4, 136, 215, 7, 112, 9, 10, 239, 12, 124, 227, 15,
  16, 122, 229, 19, 20, 121, 230, 23, 24, 120, 231, 27, 119, 29, 30, 232,
  32, 143, 208, 35, 131, 37, 38, 220, 133, 41, 42, 218, 134, 45, 46, 217,
  135, 49, 50, 216, 52, 159, 192, 55, 147, 57, 58, 204, 149, 61, 62, 202,
  150, 65, 66, 201, 151, 69, 70, 200, 72, 180, 171, 75, 76, 178, 173, 79,
  80, 177, 174, 83, 84, 176, 175, 87, 161, 89, 90, 190, 162, 93, 94, 189,
  163, 97, 98, 188, 164, 101, 102, 187, 165, 105, 106, 186, 166, 109, 110, 185,
  8, 113, 114, 115, 116, 117, 118, 28, 25, 21, 17, 123, 13, 125, 126, 127,
  128, 129, 130, 36, 132, 40, 44, 48, 5, 137, 138, 139, 140, 141, 142, 33,
  144, 145, 146, 56, 148, 60, 64, 68, 1, 153, 154, 155, 156, 157, 158, 53,
  160, 88, 92, 96, 100, 104, 108, 184, 168, 169, 170, 74, 172, 78, 82, 86,
  85, 81, 77, 179, 73, 181, 182, 183, 167, 111, 107, 103, 99, 95, 91, 191,
  54, 193, 194, 195, 196, 197, 198, 2, 71, 67, 63, 203, 59, 205, 206, 207,
  34, 209, 210, 211, 212, 213, 214, 6, 51, 47, 43, 219, 39, 221, 222, 223,
  224, 225, 226, 14, 228, 18, 22, 26, 31, 233, 234, 235, 236, 237, 238, 11
]

theorem root_reflection_bound_5 :
    ∀ i : Fin 240, rootReflectionArray5[i.val]! < 240 := by
  decide

def rootReflectionIndex5 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray5[i.val]!, root_reflection_bound_5 i⟩

theorem root_reflection_involution_5 :
    ∀ i : Fin 240, rootReflectionIndex5 (rootReflectionIndex5 i) = i := by
  decide

theorem root_reflection_divisible_5 :
    ∀ i : Fin 240, rootDot i (167 : Fin 240) =
      4 * (rootDot i (167 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_5 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex5 i) t =
        rootCoord i t - (rootDot i (167 : Fin 240) / 4) *
          rootCoord (167 : Fin 240) t := by
  decide

theorem root_reflection_relation_5 (i j : Fin 240) :
    rootRelation (rootReflectionIndex5 i) (rootReflectionIndex5 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex5
    (167 : Fin 240) root_reflection_divisible_5
    root_reflection_coordinate_5 i j

theorem root_reflection_transfer_5
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex5 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex5 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex5
    root_reflection_involution_5 root_reflection_relation_5 i hi

end Continuance.SourcePairFiltering
