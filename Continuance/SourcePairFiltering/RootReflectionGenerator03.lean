import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 3, source root index 162.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray3 : Array Nat := #[
  0, 157, 194, 3, 4, 141, 210, 7, 117, 9, 10, 234, 121, 13, 14, 230,
  16, 127, 224, 19, 124, 21, 22, 227, 24, 125, 226, 27, 114, 29, 30, 237,
  32, 138, 213, 35, 36, 134, 217, 39, 128, 41, 42, 223, 44, 131, 220, 47,
  130, 49, 50, 221, 52, 154, 197, 55, 56, 150, 201, 59, 144, 61, 62, 207,
  64, 147, 204, 67, 146, 69, 70, 205, 177, 73, 74, 174, 76, 183, 168, 79,
  180, 81, 82, 171, 84, 181, 170, 87, 88, 187, 164, 91, 184, 93, 94, 167,
  96, 185, 166, 99, 100, 161, 190, 103, 160, 105, 106, 191, 108, 188, 163, 111,
  112, 113, 28, 115, 116, 8, 118, 119, 120, 12, 122, 123, 20, 25, 126, 17,
  40, 129, 48, 45, 132, 133, 37, 135, 136, 137, 33, 139, 140, 5, 142, 143,
  60, 145, 68, 65, 148, 149, 57, 151, 152, 153, 53, 155, 156, 1, 158, 159,
  104, 101, 189, 110, 90, 165, 98, 95, 78, 169, 86, 83, 172, 173, 75, 175,
  176, 72, 178, 179, 80, 85, 182, 77, 92, 97, 186, 89, 109, 162, 102, 107,
  192, 193, 2, 195, 196, 54, 198, 199, 200, 58, 202, 203, 66, 71, 206, 63,
  208, 209, 6, 211, 212, 34, 214, 215, 216, 38, 218, 219, 46, 51, 222, 43,
  18, 225, 26, 23, 228, 229, 15, 231, 232, 233, 11, 235, 236, 31, 238, 239
]

theorem root_reflection_bound_3 :
    ∀ i : Fin 240, rootReflectionArray3[i.val]! < 240 := by
  decide

def rootReflectionIndex3 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray3[i.val]!, root_reflection_bound_3 i⟩

theorem root_reflection_involution_3 :
    ∀ i : Fin 240, rootReflectionIndex3 (rootReflectionIndex3 i) = i := by
  decide

theorem root_reflection_divisible_3 :
    ∀ i : Fin 240, rootDot i (162 : Fin 240) =
      4 * (rootDot i (162 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_3 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex3 i) t =
        rootCoord i t - (rootDot i (162 : Fin 240) / 4) *
          rootCoord (162 : Fin 240) t := by
  decide

theorem root_reflection_relation_3 (i j : Fin 240) :
    rootRelation (rootReflectionIndex3 i) (rootReflectionIndex3 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex3
    (162 : Fin 240) root_reflection_divisible_3
    root_reflection_coordinate_3 i j

theorem root_reflection_transfer_3
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex3 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex3 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex3
    root_reflection_involution_3 root_reflection_relation_3 i hi

end Continuance.SourcePairFiltering
