import Continuance.SourcePairFiltering.RootIntersectionAlgebra

/-!
# Reflection transport for the PUB04 source roots

These statements use only an involutive root-index map and a checked
coordinate reflection formula. Each concrete generator supplies those
premises from the CSV-derived root list.
-/

namespace Continuance.SourcePairFiltering

private theorem dot_sub_reflect_generic (x y a : Fin 8 → Int) (cx cy : Int) :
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

theorem root_reflection_preserves_dot
    (f : Fin 240 → Fin 240) (a : Fin 240)
    (divisible : ∀ i, rootDot i a = 4 * (rootDot i a / 4))
    (coordinates : ∀ i t,
      rootCoord (f i) t =
        rootCoord i t - (rootDot i a / 4) * rootCoord a t)
    (i j : Fin 240) :
    rootDot (f i) (f j) = rootDot i j := by
  let ci := rootDot i a / 4
  let cj := rootDot j a / 4
  calc
    rootDot (f i) (f j) =
        ∑ t : Fin 8,
          (rootCoord i t - ci * rootCoord a t) *
          (rootCoord j t - cj * rootCoord a t) := by
            simp [rootDot, coordinates, ci, cj]
    _ = rootDot i j - cj * rootDot i a -
          ci * rootDot a j + ci * cj * rootDot a a := by
            exact dot_sub_reflect_generic (rootCoord i) (rootCoord j)
              (rootCoord a) ci cj
    _ = rootDot i j := by
          have hi : rootDot i a = 4 * ci := by simpa [ci] using divisible i
          have hj : rootDot j a = 4 * cj := by simpa [cj] using divisible j
          rw [root_dot_comm a j, root_all_squared_norm_eight a, hi, hj]
          ring

theorem root_reflection_preserves_relation
    (f : Fin 240 → Fin 240) (a : Fin 240)
    (divisible : ∀ i, rootDot i a = 4 * (rootDot i a / 4))
    (coordinates : ∀ i t,
      rootCoord (f i) t =
        rootCoord i t - (rootDot i a / 4) * rootCoord a t)
    (i j : Fin 240) :
    rootRelation (f i) (f j) = rootRelation i j := by
  simp [rootRelation,
    root_reflection_preserves_dot f a divisible coordinates i j]

theorem root_reflection_intersection_count
    (f : Fin 240 → Fin 240)
    (involution : ∀ i, f (f i) = i)
    (preserves_relation : ∀ i j,
      rootRelation (f i) (f j) = rootRelation i j)
    (i j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount (f i) (f j) t =
      rootNeighborIntersectionCount i j t := by
  have hinj : Function.Injective f := by
    intro x y h
    have h' := congrArg f h
    simpa only [involution] using h'
  have hsurj : Function.Surjective f := by
    intro y
    exact ⟨f y, involution y⟩
  unfold rootNeighborIntersectionCount
  apply (Finset.card_bijective f ⟨hinj, hsurj⟩
    (s := Finset.univ.filter (fun k : Fin 240 =>
      rootRelation k j = t ∧ rootRelation i k = 1))
    (t := Finset.univ.filter (fun k : Fin 240 =>
      rootRelation k (f j) = t ∧ rootRelation (f i) k = 1)) ?_).symm
  intro k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp [preserves_relation]

theorem root_reflection_transfers_intersection_row
    (f : Fin 240 → Fin 240)
    (involution : ∀ i, f (f i) = i)
    (preserves_relation : ∀ i j,
      rootRelation (f i) (f j) = rootRelation i j)
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (f i) j t =
      rootIntersectionNumber (rootRelation (f i) j) t := by
  intro j t
  let pre := f j
  have hj : f pre = j := involution j
  calc
    rootNeighborIntersectionCount (f i) j t =
        rootNeighborIntersectionCount (f i) (f pre) t := by rw [hj]
    _ = rootNeighborIntersectionCount i pre t :=
      root_reflection_intersection_count f involution
        preserves_relation i pre t
    _ = rootIntersectionNumber (rootRelation i pre) t := hi pre t
    _ = rootIntersectionNumber (rootRelation (f i) j) t := by
          rw [← preserves_relation i pre, hj]

end Continuance.SourcePairFiltering
