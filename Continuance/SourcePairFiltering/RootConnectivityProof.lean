import Continuance.SourcePairFiltering.RootConnectivity

/-!
# Concrete connectivity of the supplied 240-root graph

The generated parent arrays are checked against the actual root inner
products in `RootConnectivity.lean`. This module assembles their
descending-distance edges into paths and uses adjacency symmetry.
-/

namespace Continuance.SourcePairFiltering

theorem root_reachable_from_zero (i : Fin 240) :
    Relation.ReflTransGen
      (fun earlier later => 0 < rootAdjacency later earlier) 0 i := by
  have reach : ∀ n : Nat, ∀ i : Fin 240, rootDistance i = n →
      Relation.ReflTransGen
        (fun earlier later => 0 < rootAdjacency later earlier) 0 i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i distance_eq
        by_cases at_zero : i = 0
        · subst i
          exact Relation.ReflTransGen.refl
        · obtain ⟨parent_lower, parent_edge⟩ := root_parent_step i at_zero
          have earlier : rootDistance (rootParent i) < n := by
            simpa [distance_eq] using parent_lower
          have parent_path := ih (rootDistance (rootParent i)) earlier
            (rootParent i) rfl
          exact Relation.ReflTransGen.tail parent_path
            (by simp [rootAdjacency, parent_edge])
  exact reach (rootDistance i) i rfl

theorem root_positive_path_reverse {a b : Fin 240}
    (path : Relation.ReflTransGen
      (fun earlier later => 0 < rootAdjacency later earlier) a b) :
    Relation.ReflTransGen
      (fun earlier later => 0 < rootAdjacency later earlier) b a := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail previous next _ edge ih =>
      have reverse_edge : 0 < rootAdjacency previous next := by
        simpa [rootAdjacency, root_relation_comm] using edge
      exact Relation.ReflTransGen.head reverse_edge ih

/-- Every pair of supplied roots is connected by positive graph edges. -/
theorem root_graph_connected (origin target : Fin 240) :
    Relation.ReflTransGen
      (fun earlier later => 0 < rootAdjacency later earlier)
      origin target := by
  exact (root_positive_path_reverse (root_reachable_from_zero origin)).trans
    (root_reachable_from_zero target)

end Continuance.SourcePairFiltering
