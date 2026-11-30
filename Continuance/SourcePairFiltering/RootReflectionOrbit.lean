import Continuance.SourcePairFiltering.RootReflectionOne
import Continuance.SourcePairFiltering.RootReflectionGenerator01
import Continuance.SourcePairFiltering.RootReflectionGenerator02
import Continuance.SourcePairFiltering.RootReflectionGenerator03
import Continuance.SourcePairFiltering.RootReflectionGenerator04
import Continuance.SourcePairFiltering.RootReflectionGenerator05
import Continuance.SourcePairFiltering.RootReflectionGenerator06
import Continuance.SourcePairFiltering.RootReflectionGenerator07

/-! PUB04 source-root orbit certificate. The parent, generator and distance
arrays are search data generated from `sources/PUB04/data/roots_doubled.csv`
SHA-256 `fec9758f0acabc2bf822ebb253af71fbc4dad944890ef233ece63de905a4ecf6`. Lean checks every decreasing parent step against
the coordinate-verified reflection maps, then transports the zero-row
intersection table to all 240 rows. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionStep (g : Fin 8) (i : Fin 240) : Fin 240 :=
  (![reflectIndex, rootReflectionIndex1, rootReflectionIndex2,
    rootReflectionIndex3, rootReflectionIndex4, rootReflectionIndex5,
    rootReflectionIndex6, rootReflectionIndex7] :
      Fin 8 → Fin 240 → Fin 240) g i

theorem root_reflection_step_transfer (g : Fin 8) (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionStep g i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionStep g i) j) t := by
  fin_cases g
  · simpa [rootReflectionStep] using reflect_transfers_intersection_row i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_1 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_2 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_3 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_4 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_5 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_6 i hi
  · simpa [rootReflectionStep] using root_reflection_transfer_7 i hi

def rootOrbitDistanceCodes : Array Nat := #[
  0, 11, 6, 15, 11, 5, 14, 11, 9, 7, 12, 13, 7, 5, 12, 8,
  5, 7, 10, 10, 5, 7, 10, 10, 7, 5, 10, 11, 7, 9, 18, 12,
  5, 7, 16, 14, 5, 1, 14, 12, 3, 3, 12, 14, 3, 3, 12, 14,
  3, 5, 14, 12, 16, 9, 6, 12, 13, 12, 10, 6, 12, 14, 8, 8,
  12, 14, 8, 8, 14, 11, 8, 10, 11, 10, 12, 8, 10, 12, 10, 10,
  10, 12, 10, 10, 12, 10, 10, 12, 9, 9, 6, 8, 9, 9, 6, 8,
  9, 10, 8, 6, 8, 8, 8, 9, 8, 8, 10, 8, 8, 8, 10, 8,
  8, 8, 8, 10, 6, 10, 10, 8, 6, 6, 6, 6, 4, 4, 4, 6,
  4, 4, 4, 4, 2, 2, 2, 4, 6, 8, 8, 6, 8, 4, 4, 6,
  12, 15, 15, 14, 13, 13, 13, 15, 10, 10, 10, 12, 8, 11, 11, 10,
  8, 8, 8, 10, 7, 9, 9, 9, 11, 10, 10, 11, 9, 9, 9, 11,
  11, 11, 11, 10, 9, 9, 9, 11, 9, 9, 9, 8, 7, 7, 7, 7,
  7, 7, 7, 7, 5, 5, 5, 5, 11, 9, 9, 11, 7, 9, 9, 7,
  15, 15, 15, 17, 13, 16, 16, 15, 13, 13, 13, 13, 11, 11, 11, 13,
  11, 11, 11, 11, 9, 9, 9, 11, 13, 14, 14, 13, 12, 11, 11, 12
]

def rootOrbitParentCodes : Array Nat := #[
  0, 152, 36, 38, 115, 128, 223, 58, 112, 120, 231, 239, 121, 124, 227, 12,
  129, 122, 229, 230, 124, 121, 230, 229, 127, 125, 228, 97, 127, 140, 211, 224,
  135, 143, 208, 216, 131, 0, 217, 220, 133, 134, 225, 218, 134, 133, 220, 217,
  132, 128, 223, 221, 151, 187, 197, 200, 155, 183, 201, 196, 157, 150, 204, 194,
  158, 149, 204, 193, 148, 159, 192, 205, 163, 180, 171, 188, 165, 178, 173, 186,
  166, 177, 174, 185, 183, 167, 184, 168, 161, 162, 16, 17, 162, 187, 20, 21,
  187, 185, 24, 25, 164, 189, 190, 187, 189, 188, 166, 191, 190, 188, 165, 191,
  24, 21, 17, 8, 13, 8, 8, 28, 25, 16, 20, 25, 48, 45, 41, 13,
  40, 48, 48, 45, 37, 37, 37, 48, 5, 33, 33, 36, 33, 40, 44, 49,
  1, 65, 61, 56, 84, 60, 64, 68, 96, 93, 89, 1, 195, 110, 106, 53,
  191, 190, 189, 96, 90, 95, 91, 95, 78, 88, 92, 97, 100, 105, 109, 86,
  85, 110, 106, 103, 98, 95, 91, 73, 100, 111, 107, 164, 120, 121, 122, 123,
  54, 2, 2, 54, 128, 129, 130, 131, 71, 67, 63, 58, 59, 137, 138, 2,
  50, 47, 43, 34, 39, 145, 146, 6, 51, 42, 46, 51, 26, 23, 19, 39,
  18, 26, 26, 23, 15, 15, 15, 26, 31, 11, 11, 14, 168, 18, 22, 27
]

def rootOrbitGeneratorCodes : Array Nat := #[
  0, 5, 6, 6, 2, 7, 7, 6, 5, 7, 7, 5, 3, 5, 5, 6,
  2, 5, 5, 4, 3, 5, 5, 4, 0, 3, 4, 6, 7, 2, 2, 7,
  7, 5, 5, 7, 5, 6, 3, 5, 5, 4, 2, 5, 5, 4, 3, 5,
  4, 0, 0, 3, 7, 2, 3, 7, 7, 2, 3, 7, 7, 4, 1, 7,
  7, 4, 3, 7, 4, 7, 7, 3, 7, 5, 5, 7, 7, 5, 5, 7,
  7, 5, 5, 7, 0, 7, 7, 0, 5, 4, 6, 6, 5, 1, 6, 6,
  0, 3, 6, 6, 5, 1, 3, 5, 0, 1, 4, 3, 0, 3, 4, 1,
  7, 7, 7, 4, 7, 3, 1, 5, 5, 4, 4, 4, 2, 2, 2, 4,
  3, 1, 3, 3, 0, 1, 3, 5, 5, 1, 3, 7, 4, 7, 7, 7,
  7, 0, 0, 5, 2, 5, 5, 5, 2, 2, 2, 4, 2, 2, 2, 5,
  0, 1, 3, 5, 3, 0, 0, 3, 3, 7, 7, 7, 7, 7, 7, 5,
  5, 7, 7, 7, 7, 7, 7, 4, 4, 5, 5, 4, 6, 6, 6, 6,
  5, 1, 3, 4, 6, 6, 6, 6, 5, 5, 5, 0, 5, 6, 6, 7,
  7, 7, 7, 4, 7, 6, 6, 5, 5, 4, 4, 4, 2, 2, 2, 4,
  3, 1, 3, 3, 0, 1, 3, 5, 5, 1, 3, 7, 6, 7, 7, 7
]

def rootOrbitDistance (i : Fin 240) : Nat :=
  rootOrbitDistanceCodes[i.val]!

theorem root_orbit_parent_in_bounds :
    ∀ i : Fin 240, rootOrbitParentCodes[i.val]! < 240 := by decide

theorem root_orbit_generator_in_bounds :
    ∀ i : Fin 240, rootOrbitGeneratorCodes[i.val]! < 8 := by decide

def rootOrbitParent (i : Fin 240) : Fin 240 :=
  ⟨rootOrbitParentCodes[i.val]!, root_orbit_parent_in_bounds i⟩

def rootOrbitGenerator (i : Fin 240) : Fin 8 :=
  ⟨rootOrbitGeneratorCodes[i.val]!, root_orbit_generator_in_bounds i⟩

theorem root_orbit_parent_step :
    ∀ i : Fin 240, i ≠ 0 →
      rootOrbitDistance (rootOrbitParent i) < rootOrbitDistance i ∧
      rootReflectionStep (rootOrbitGenerator i) (rootOrbitParent i) = i := by
  decide

/-- Every source-root pair has the five-class neighbour-intersection counts. -/
theorem root_intersection_all_rows (i j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t := by
  have rows : ∀ n : Nat, ∀ i : Fin 240, rootOrbitDistance i = n →
      ∀ j t, rootNeighborIntersectionCount i j t =
        rootIntersectionNumber (rootRelation i j) t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i distance_eq
        by_cases at_zero : i = 0
        · subst i
          exact root_intersection_zero_row
        · obtain ⟨parent_lower, parent_step⟩ :=
            root_orbit_parent_step i at_zero
          have earlier : rootOrbitDistance (rootOrbitParent i) < n := by
            simpa [distance_eq] using parent_lower
          have parent_rows := ih (rootOrbitDistance (rootOrbitParent i))
            earlier (rootOrbitParent i) rfl
          have moved := root_reflection_step_transfer
            (rootOrbitGenerator i) (rootOrbitParent i) parent_rows
          rw [parent_step] at moved
          exact moved
  exact rows (rootOrbitDistance i) i rfl j t

theorem root_intersection_regular : RootIntersectionRegular := by
  intro i j t
  exact root_intersection_all_rows i j t

end Continuance.SourcePairFiltering
