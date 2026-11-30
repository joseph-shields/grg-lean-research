import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator 7, source root index 175.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray7 : Array Nat := #[
  0, 144, 207, 3, 4, 128, 223, 7, 8, 120, 231, 11, 12, 116, 235, 15,
  16, 114, 237, 19, 20, 113, 238, 23, 112, 25, 26, 239, 127, 29, 30, 224,
  135, 33, 34, 216, 139, 37, 38, 212, 141, 41, 42, 210, 142, 45, 46, 209,
  48, 143, 208, 51, 151, 53, 54, 200, 155, 57, 58, 196, 157, 61, 62, 194,
  158, 65, 66, 193, 68, 159, 192, 71, 163, 73, 74, 188, 165, 77, 78, 186,
  166, 81, 82, 185, 84, 167, 184, 87, 169, 89, 90, 182, 170, 93, 94, 181,
  96, 171, 180, 99, 172, 101, 102, 179, 104, 173, 178, 107, 108, 174, 177, 111,
  24, 21, 17, 115, 13, 117, 118, 119, 9, 121, 122, 123, 124, 125, 126, 28,
  5, 129, 130, 131, 132, 133, 134, 32, 136, 137, 138, 36, 140, 40, 44, 49,
  1, 145, 146, 147, 148, 149, 150, 52, 152, 153, 154, 56, 156, 60, 64, 69,
  160, 161, 162, 72, 164, 76, 80, 85, 168, 88, 92, 97, 100, 105, 109, 176,
  175, 110, 106, 103, 98, 95, 91, 183, 86, 83, 79, 187, 75, 189, 190, 191,
  70, 67, 63, 195, 59, 197, 198, 199, 55, 201, 202, 203, 204, 205, 206, 2,
  50, 47, 43, 211, 39, 213, 214, 215, 35, 217, 218, 219, 220, 221, 222, 6,
  31, 225, 226, 227, 228, 229, 230, 10, 232, 233, 234, 14, 236, 18, 22, 27
]

theorem root_reflection_bound_7 :
    ∀ i : Fin 240, rootReflectionArray7[i.val]! < 240 := by
  decide

def rootReflectionIndex7 (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray7[i.val]!, root_reflection_bound_7 i⟩

theorem root_reflection_involution_7 :
    ∀ i : Fin 240, rootReflectionIndex7 (rootReflectionIndex7 i) = i := by
  decide

theorem root_reflection_divisible_7 :
    ∀ i : Fin 240, rootDot i (175 : Fin 240) =
      4 * (rootDot i (175 : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_7 :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex7 i) t =
        rootCoord i t - (rootDot i (175 : Fin 240) / 4) *
          rootCoord (175 : Fin 240) t := by
  decide

theorem root_reflection_relation_7 (i j : Fin 240) :
    rootRelation (rootReflectionIndex7 i) (rootReflectionIndex7 j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex7
    (175 : Fin 240) root_reflection_divisible_7
    root_reflection_coordinate_7 i j

theorem root_reflection_transfer_7
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex7 i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex7 i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex7
    root_reflection_involution_7 root_reflection_relation_7 i hi

end Continuance.SourcePairFiltering
