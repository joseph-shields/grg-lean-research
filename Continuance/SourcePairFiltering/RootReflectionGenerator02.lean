import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 2, source root index 195.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray2 : Array Nat := #[
  0, 163, 188, 3, 115, 5, 6, 236, 8, 139, 212, 11, 12, 135, 216, 15,
  129, 17, 18, 222, 130, 21, 22, 221, 24, 131, 220, 27, 28, 140, 211, 31,
  116, 33, 34, 235, 120, 37, 38, 231, 40, 126, 225, 43, 44, 125, 226, 47,
  124, 49, 50, 227, 52, 187, 164, 55, 56, 183, 168, 59, 177, 61, 62, 174,
  178, 65, 66, 173, 68, 179, 172, 71, 144, 73, 74, 207, 76, 150, 201, 79,
  80, 149, 202, 83, 148, 85, 86, 203, 88, 154, 197, 91, 92, 153, 198, 95,
  152, 97, 98, 199, 192, 101, 102, 159, 104, 193, 158, 107, 108, 194, 157, 111,
  112, 113, 114, 4, 32, 117, 118, 119, 36, 121, 122, 123, 48, 45, 41, 127,
  128, 16, 20, 25, 132, 133, 134, 13, 136, 137, 138, 9, 29, 141, 142, 143,
  72, 145, 146, 147, 84, 81, 77, 151, 96, 93, 89, 155, 195, 110, 106, 103,
  160, 161, 162, 1, 54, 165, 166, 167, 58, 169, 170, 171, 70, 67, 63, 175,
  176, 60, 64, 69, 180, 181, 182, 57, 184, 185, 186, 53, 2, 189, 190, 191,
  100, 105, 109, 156, 196, 90, 94, 99, 200, 78, 82, 87, 204, 205, 206, 75,
  208, 209, 210, 30, 10, 213, 214, 215, 14, 217, 218, 219, 26, 23, 19, 223,
  224, 42, 46, 51, 228, 229, 230, 39, 232, 233, 234, 35, 7, 237, 238, 239
]

theorem root_reflection_bound_2 :
    ∀ i : Fin 240, rootReflectionArray2[i.val]! < 240 := by
  decide

def rootReflectionIndex2 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray2[i.val]!, root_reflection_bound_2 i⟩

theorem root_reflection_involution_2 :
    ∀ i : Fin 240, rootReflectionIndex2 (rootReflectionIndex2 i) = i := by
  decide

theorem root_reflection_divisible_2 :
    ∀ i : Fin 240, rootDot i (195 : Fin 240) =
      4 * (rootDot i (195 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_2 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex2 i) t =
        rootCoord i t - (rootDot i (195 : Fin 240) / 4) *
          rootCoord (195 : Fin 240) t := by
  decide

theorem root_reflection_relation_2 (i j : Fin 240) :
    rootRelation (rootReflectionIndex2 i) (rootReflectionIndex2 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex2
    (195 : Fin 240) root_reflection_divisible_2
    root_reflection_coordinate_2 i j

theorem root_reflection_transfer_2
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex2 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex2 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex2
    root_reflection_involution_2 root_reflection_relation_2 i hi

end Continuance.SourcePairFiltering
