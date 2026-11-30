import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 6, source root index 15.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray6 : Array Nat := #[
  37, 39, 36, 38, 57, 59, 56, 58, 73, 75, 72, 74, 15, 13, 14, 12,
  90, 91, 88, 89, 94, 95, 92, 93, 98, 99, 96, 97, 28, 29, 30, 31,
  32, 33, 34, 35, 2, 0, 3, 1, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 6, 4, 7, 5, 60, 61, 62, 63,
  64, 65, 66, 67, 68, 69, 70, 71, 10, 8, 11, 9, 76, 77, 78, 79,
  80, 81, 82, 83, 84, 85, 86, 87, 18, 19, 16, 17, 22, 23, 20, 21,
  26, 27, 24, 25, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
  180, 181, 182, 183, 116, 117, 118, 119, 188, 189, 190, 191, 124, 125, 126, 127,
  196, 197, 198, 199, 132, 133, 134, 135, 204, 205, 206, 207, 140, 141, 142, 143,
  212, 213, 214, 215, 148, 149, 150, 151, 220, 221, 222, 223, 156, 157, 158, 159,
  228, 229, 230, 231, 164, 165, 166, 167, 236, 237, 238, 239, 172, 173, 174, 175,
  176, 177, 178, 179, 112, 113, 114, 115, 184, 185, 186, 187, 120, 121, 122, 123,
  192, 193, 194, 195, 128, 129, 130, 131, 200, 201, 202, 203, 136, 137, 138, 139,
  208, 209, 210, 211, 144, 145, 146, 147, 216, 217, 218, 219, 152, 153, 154, 155,
  224, 225, 226, 227, 160, 161, 162, 163, 232, 233, 234, 235, 168, 169, 170, 171
]

theorem root_reflection_bound_6 :
    ∀ i : Fin 240, rootReflectionArray6[i.val]! < 240 := by
  decide

def rootReflectionIndex6 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray6[i.val]!, root_reflection_bound_6 i⟩

theorem root_reflection_involution_6 :
    ∀ i : Fin 240, rootReflectionIndex6 (rootReflectionIndex6 i) = i := by
  decide

theorem root_reflection_divisible_6 :
    ∀ i : Fin 240, rootDot i (15 : Fin 240) =
      4 * (rootDot i (15 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_6 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex6 i) t =
        rootCoord i t - (rootDot i (15 : Fin 240) / 4) *
          rootCoord (15 : Fin 240) t := by
  decide

theorem root_reflection_relation_6 (i j : Fin 240) :
    rootRelation (rootReflectionIndex6 i) (rootReflectionIndex6 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex6
    (15 : Fin 240) root_reflection_divisible_6
    root_reflection_coordinate_6 i j

theorem root_reflection_transfer_6
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex6 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex6 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex6
    root_reflection_involution_6 root_reflection_relation_6 i hi

end Continuance.SourcePairFiltering
