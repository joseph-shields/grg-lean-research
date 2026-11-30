import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 4, source root index 164.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray4 : Array Nat := #[
  0, 155, 196, 3, 4, 139, 212, 7, 115, 9, 10, 236, 12, 127, 224, 15,
  121, 17, 18, 230, 122, 21, 22, 229, 24, 123, 228, 27, 116, 29, 30, 235,
  32, 140, 211, 35, 128, 37, 38, 223, 40, 134, 217, 43, 44, 133, 218, 47,
  132, 49, 50, 219, 52, 156, 195, 55, 144, 57, 58, 207, 60, 150, 201, 63,
  64, 149, 202, 67, 148, 69, 70, 203, 72, 183, 168, 75, 177, 77, 78, 174,
  178, 81, 82, 173, 84, 179, 172, 87, 88, 162, 189, 91, 92, 161, 190, 95,
  160, 97, 98, 191, 184, 101, 102, 167, 104, 185, 166, 107, 108, 186, 165, 111,
  112, 113, 114, 8, 28, 117, 118, 119, 120, 16, 20, 25, 124, 125, 126, 13,
  36, 129, 130, 131, 48, 45, 41, 135, 136, 137, 138, 5, 33, 141, 142, 143,
  56, 145, 146, 147, 68, 65, 61, 151, 152, 153, 154, 1, 53, 157, 158, 159,
  96, 93, 89, 163, 187, 110, 106, 103, 74, 169, 170, 171, 86, 83, 79, 175,
  176, 76, 80, 85, 180, 181, 182, 73, 100, 105, 109, 164, 188, 90, 94, 99,
  192, 193, 194, 54, 2, 197, 198, 199, 200, 62, 66, 71, 204, 205, 206, 59,
  208, 209, 210, 34, 6, 213, 214, 215, 216, 42, 46, 51, 220, 221, 222, 39,
  14, 225, 226, 227, 26, 23, 19, 231, 232, 233, 234, 31, 11, 237, 238, 239
]

theorem root_reflection_bound_4 :
    ∀ i : Fin 240, rootReflectionArray4[i.val]! < 240 := by
  decide

def rootReflectionIndex4 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray4[i.val]!, root_reflection_bound_4 i⟩

theorem root_reflection_involution_4 :
    ∀ i : Fin 240, rootReflectionIndex4 (rootReflectionIndex4 i) = i := by
  decide

theorem root_reflection_divisible_4 :
    ∀ i : Fin 240, rootDot i (164 : Fin 240) =
      4 * (rootDot i (164 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_4 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex4 i) t =
        rootCoord i t - (rootDot i (164 : Fin 240) / 4) *
          rootCoord (164 : Fin 240) t := by
  decide

theorem root_reflection_relation_4 (i j : Fin 240) :
    rootRelation (rootReflectionIndex4 i) (rootReflectionIndex4 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex4
    (164 : Fin 240) root_reflection_divisible_4
    root_reflection_coordinate_4 i j

theorem root_reflection_transfer_4
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex4 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex4 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex4
    root_reflection_involution_4 root_reflection_relation_4 i hi

end Continuance.SourcePairFiltering
