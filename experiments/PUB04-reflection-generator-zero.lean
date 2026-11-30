import Continuance.SourcePairFiltering.RootGeometry

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def reflectIndexArray : Array Nat := #[
  0, 159, 192, 3, 4, 143, 208, 7, 119, 9, 10, 232, 123, 13, 14, 228,
  125, 17, 18, 226, 126, 21, 22, 225, 127, 25, 26, 224, 112, 29, 30, 239,
  32, 136, 215, 35, 36, 132, 219, 39, 40, 130, 221, 43, 44, 129, 222, 47,
  48, 128, 223, 51, 52, 152, 199, 55, 56, 148, 203, 59, 60, 146, 205, 63,
  64, 145, 206, 67, 68, 144, 207, 71, 179, 73, 74, 172, 181, 77, 78, 170,
  182, 81, 82, 169, 183, 85, 86, 168, 185, 89, 90, 166, 186, 93, 94, 165,
  187, 97, 98, 164, 188, 101, 102, 163, 189, 105, 106, 162, 190, 109, 110, 161,
  28, 113, 114, 115, 116, 117, 118, 8, 120, 121, 122, 12, 124, 16, 20, 24,
  49, 45, 41, 131, 37, 133, 134, 135, 33, 137, 138, 139, 140, 141, 142, 5,
  69, 65, 61, 147, 57, 149, 150, 151, 53, 153, 154, 155, 156, 157, 158, 1,
  191, 111, 107, 103, 99, 95, 91, 167, 87, 83, 79, 171, 75, 173, 174, 175,
  176, 177, 178, 72, 180, 76, 80, 84, 184, 88, 92, 96, 100, 104, 108, 160,
  2, 193, 194, 195, 196, 197, 198, 54, 200, 201, 202, 58, 204, 62, 66, 70,
  6, 209, 210, 211, 212, 213, 214, 34, 216, 217, 218, 38, 220, 42, 46, 50,
  27, 23, 19, 227, 15, 229, 230, 231, 11, 233, 234, 235, 236, 237, 238, 31
]

theorem reflect_index_in_range : ∀ i : Fin 240, reflectIndexArray[i.val]! < 240 := by
  decide

def reflectIndex (i : Fin 240) : Fin 240 :=
  ⟨reflectIndexArray[i.val]!, reflect_index_in_range i⟩

theorem reflect_index_involution : ∀ i : Fin 240, reflectIndex (reflectIndex i) = i := by
  decide

theorem reflect_dot_divisible : ∀ i : Fin 240, rootDot i (160 : Fin 240) =
    4 * (rootDot i (160 : Fin 240) / 4) := by
  decide

theorem reflect_coordinate_identity : ∀ i : Fin 240, ∀ t : Fin 8,
    rootCoord (reflectIndex i) t =
      rootCoord i t - (rootDot i (160 : Fin 240) / 4) * rootCoord (160 : Fin 240) t := by
  decide

end Continuance.SourcePairFiltering
