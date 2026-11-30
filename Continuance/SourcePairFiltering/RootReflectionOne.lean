import Continuance.SourcePairFiltering.RootGeometryBridge
import Continuance.SourcePairFiltering.RootIntersectionAlgebra
import Continuance.SourcePairFiltering.RootIntersectionZeroRow
import Mathlib.Tactic

/-! First source-bound E8 root reflection (root index 160). The array is
checked against the exact reflected-coordinate formula for every source root.
The full eight-generator transitivity argument remains open. -/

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

private theorem dot_sub_reflect (x y a : Fin 8 → Int) (cx cy : Int) :
    (∑ t, (x t - cx * a t) * (y t - cy * a t)) =
      (∑ t, x t * y t) - cy * (∑ t, x t * a t) -
        cx * (∑ t, a t * y t) + cx * cy * (∑ t, a t * a t) := by
  calc
    (∑ t, (x t - cx * a t) * (y t - cy * a t)) =
        ∑ t, (x t * y t - cy * (x t * a t) -
          cx * (a t * y t) + cx * cy * (a t * a t)) := by
            apply Finset.sum_congr rfl
            intro t _
            ring
    _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]

theorem reflect_preserves_dot (i j : Fin 240) :
    rootDot (reflectIndex i) (reflectIndex j) = rootDot i j := by
  let a : Fin 240 := 160
  let ci := rootDot i a / 4
  let cj := rootDot j a / 4
  have hcoords (k : Fin 240) (t : Fin 8) :
      rootCoord (reflectIndex k) t =
        rootCoord k t - (rootDot k a / 4) * rootCoord a t := by
    exact reflect_coordinate_identity k t
  calc
    rootDot (reflectIndex i) (reflectIndex j) =
        ∑ t : Fin 8,
          (rootCoord i t - ci * rootCoord a t) *
          (rootCoord j t - cj * rootCoord a t) := by
            simp [rootDot, hcoords, ci, cj]
    _ = rootDot i j - cj * rootDot i a -
          ci * rootDot a j + ci * cj * rootDot a a := by
            exact dot_sub_reflect (rootCoord i) (rootCoord j)
              (rootCoord a) ci cj
    _ = rootDot i j := by
          have hi := reflect_dot_divisible i
          have hj := reflect_dot_divisible j
          have ha := root_all_squared_norm_eight a
          have hi' : rootDot i a = 4 * ci := by simpa [ci, a] using hi
          have hj' : rootDot j a = 4 * cj := by simpa [cj, a] using hj
          rw [root_dot_comm a j, ha, hi', hj']
          ring

theorem reflect_preserves_relation (i j : Fin 240) :
    rootRelation (reflectIndex i) (reflectIndex j) = rootRelation i j := by
  simp [rootRelation, reflect_preserves_dot]

theorem reflect_neighbor_intersection_count (i j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount (reflectIndex i) (reflectIndex j) t =
      rootNeighborIntersectionCount i j t := by
  have hinj : Function.Injective reflectIndex := by
    intro x y h
    have h' := congrArg reflectIndex h
    simpa only [reflect_index_involution] using h'
  have hsurj : Function.Surjective reflectIndex := by
    intro y
    exact ⟨reflectIndex y, reflect_index_involution y⟩
  unfold rootNeighborIntersectionCount
  apply (Finset.card_bijective reflectIndex ⟨hinj, hsurj⟩
    (s := Finset.univ.filter (fun k : Fin 240 =>
      rootRelation k j = t ∧ rootRelation i k = 1))
    (t := Finset.univ.filter (fun k : Fin 240 =>
      rootRelation k (reflectIndex j) = t ∧
      rootRelation (reflectIndex i) k = 1)) ?_).symm
  intro k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [reflect_preserves_relation]

theorem reflect_transfers_intersection_row
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (reflectIndex i) j t =
      rootIntersectionNumber (rootRelation (reflectIndex i) j) t := by
  intro j t
  let pre := reflectIndex j
  have hj : reflectIndex pre = j := reflect_index_involution j
  calc
    rootNeighborIntersectionCount (reflectIndex i) j t =
        rootNeighborIntersectionCount (reflectIndex i) (reflectIndex pre) t := by
          rw [hj]
    _ = rootNeighborIntersectionCount i pre t :=
      reflect_neighbor_intersection_count i pre t
    _ = rootIntersectionNumber (rootRelation i pre) t := hi pre t
    _ = rootIntersectionNumber (rootRelation (reflectIndex i) j) t := by
          rw [← reflect_preserves_relation i pre, hj]

theorem root_intersection_reflected_zero_row (j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount (reflectIndex 0) j t =
      rootIntersectionNumber (rootRelation (reflectIndex 0) j) t :=
  reflect_transfers_intersection_row 0 root_intersection_zero_row j t

end Continuance.SourcePairFiltering
