import Continuance.SourcePairFiltering.RootRegularityBlock00
import Continuance.SourcePairFiltering.RootRegularityBlock01
import Continuance.SourcePairFiltering.RootRegularityBlock02
import Continuance.SourcePairFiltering.RootRegularityBlock03
import Continuance.SourcePairFiltering.RootRegularityBlock04
import Continuance.SourcePairFiltering.RootRegularityBlock05
import Continuance.SourcePairFiltering.RootRegularityBlock06
import Continuance.SourcePairFiltering.RootRegularityBlock07
import Continuance.SourcePairFiltering.RootRegularityBlock08
import Continuance.SourcePairFiltering.RootRegularityBlock09
import Continuance.SourcePairFiltering.RootRegularityBlock10
import Continuance.SourcePairFiltering.RootRegularityBlock11
import Continuance.SourcePairFiltering.RootRegularityBlock12
import Continuance.SourcePairFiltering.RootRegularityBlock13
import Continuance.SourcePairFiltering.RootRegularityBlock14
import Continuance.SourcePairFiltering.RootGeometryBridge

/-! Uniform five-class counts over all 240 supplied PUB04 roots.
Each 16-row block is checked by the Lean kernel against the decoded CSV data. -/

namespace Continuance.SourcePairFiltering

theorem root_all_row_populations (i : Fin 240) (s : Fin 5) :
    (Finset.univ.filter (fun j : Fin 240 => rootRelation i j = s)).card =
      rootClassPopulation s := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (finProdFinEquiv (m := 15) (n := 16) (b, k)) j = s)).card =
        rootGeometryPopulation s := by
    intro b
    fin_cases b
    · exact fun k => root_block_0_populations k s
    · exact fun k => root_block_1_populations k s
    · exact fun k => root_block_2_populations k s
    · exact fun k => root_block_3_populations k s
    · exact fun k => root_block_4_populations k s
    · exact fun k => root_block_5_populations k s
    · exact fun k => root_block_6_populations k s
    · exact fun k => root_block_7_populations k s
    · exact fun k => root_block_8_populations k s
    · exact fun k => root_block_9_populations k s
    · exact fun k => root_block_10_populations k s
    · exact fun k => root_block_11_populations k s
    · exact fun k => root_block_12_populations k s
    · exact fun k => root_block_13_populations k s
    · exact fun k => root_block_14_populations k s
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi, root_geometry_population_matches_class_table] using blocks b k

theorem root_all_column_populations (j : Fin 240) (s : Fin 5) :
    (Finset.univ.filter (fun i : Fin 240 => rootRelation i j = s)).card =
      rootClassPopulation s := by
  have sets_equal :
      (Finset.univ.filter (fun i : Fin 240 => rootRelation i j = s)) =
        Finset.univ.filter (fun i : Fin 240 => rootRelation j i = s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [root_relation_comm]
  rw [sets_equal]
  exact root_all_row_populations j s

theorem root_adjacency_regular (i : Fin 240) :
    (∑ j, rootAdjacency i j) = 56 := by
  have h := root_all_row_populations i (1 : Fin 5)
  calc
    (∑ j, rootAdjacency i j) =
        ∑ j, if rootRelation i j = (1 : Fin 5) then (1 : ℝ) else 0 := rfl
    _ = ((Finset.univ.filter (fun j : Fin 240 =>
          rootRelation i j = 1)).card : ℝ) := Finset.sum_boole _ _
    _ = 56 := by rw [h]; rfl

end Continuance.SourcePairFiltering
