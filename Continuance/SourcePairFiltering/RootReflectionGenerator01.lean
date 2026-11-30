import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 1, source root index 190.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray1 : Array Nat := #[
  0, 158, 193, 3, 4, 142, 209, 7, 118, 9, 10, 233, 122, 13, 14, 229,
  124, 17, 18, 227, 20, 127, 224, 23, 24, 126, 225, 27, 113, 29, 30, 238,
  32, 137, 214, 35, 36, 133, 218, 39, 40, 131, 220, 43, 128, 45, 46, 223,
  129, 49, 50, 222, 52, 153, 198, 55, 56, 149, 202, 59, 60, 147, 204, 63,
  144, 65, 66, 207, 145, 69, 70, 206, 178, 73, 74, 173, 180, 77, 78, 171,
  80, 183, 168, 83, 84, 182, 169, 87, 184, 89, 90, 167, 92, 187, 164, 95,
  96, 186, 165, 99, 100, 189, 162, 103, 104, 188, 163, 107, 160, 109, 110, 191,
  112, 28, 114, 115, 116, 117, 8, 119, 120, 121, 12, 123, 16, 125, 25, 21,
  44, 48, 130, 41, 132, 37, 134, 135, 136, 33, 138, 139, 140, 141, 5, 143,
  64, 68, 146, 61, 148, 57, 150, 151, 152, 53, 154, 155, 156, 157, 1, 159,
  108, 190, 102, 106, 94, 98, 166, 91, 82, 86, 170, 79, 172, 75, 174, 175,
  176, 177, 72, 179, 76, 181, 85, 81, 88, 185, 97, 93, 105, 101, 161, 111,
  192, 2, 194, 195, 196, 197, 54, 199, 200, 201, 58, 203, 62, 205, 71, 67,
  208, 6, 210, 211, 212, 213, 34, 215, 216, 217, 38, 219, 42, 221, 51, 47,
  22, 26, 226, 19, 228, 15, 230, 231, 232, 11, 234, 235, 236, 237, 31, 239
]

theorem root_reflection_bound_1 :
    ∀ i : Fin 240, rootReflectionArray1[i.val]! < 240 := by
  decide

def rootReflectionIndex1 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray1[i.val]!, root_reflection_bound_1 i⟩

theorem root_reflection_involution_1 :
    ∀ i : Fin 240, rootReflectionIndex1 (rootReflectionIndex1 i) = i := by
  decide

theorem root_reflection_divisible_1 :
    ∀ i : Fin 240, rootDot i (190 : Fin 240) =
      4 * (rootDot i (190 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_1 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex1 i) t =
        rootCoord i t - (rootDot i (190 : Fin 240) / 4) *
          rootCoord (190 : Fin 240) t := by
  decide

theorem root_reflection_relation_1 (i j : Fin 240) :
    rootRelation (rootReflectionIndex1 i) (rootReflectionIndex1 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex1
    (190 : Fin 240) root_reflection_divisible_1
    root_reflection_coordinate_1 i j

theorem root_reflection_transfer_1
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex1 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex1 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex1
    root_reflection_involution_1 root_reflection_relation_1 i hi

end Continuance.SourcePairFiltering
