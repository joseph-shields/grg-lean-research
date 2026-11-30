import Continuance.SourcePairFiltering.RootFirstTableBlock00
import Continuance.SourcePairFiltering.RootFirstTableBlock01
import Continuance.SourcePairFiltering.RootFirstTableBlock02
import Continuance.SourcePairFiltering.RootFirstTableBlock03
import Continuance.SourcePairFiltering.RootFirstTableBlock04
import Continuance.SourcePairFiltering.RootFirstTableBlock05
import Continuance.SourcePairFiltering.RootFirstTableBlock06
import Continuance.SourcePairFiltering.RootFirstTableBlock07
import Continuance.SourcePairFiltering.RootFirstTableBlock08
import Continuance.SourcePairFiltering.RootFirstTableBlock09
import Continuance.SourcePairFiltering.RootFirstTableBlock10
import Continuance.SourcePairFiltering.RootFirstTableBlock11
import Continuance.SourcePairFiltering.RootFirstTableBlock12
import Continuance.SourcePairFiltering.RootFirstTableBlock13
import Continuance.SourcePairFiltering.RootFirstTableBlock14
import Mathlib.Tactic.FinCases

/-! The source's level-28 table row equals each doubled-coordinate dot. -/

namespace Continuance.SourcePairFiltering

theorem root_first_coefficient_dot (i j : Fin 240) :
    rootDot i j = rootFirstCoefficientInt (rootRelation i j) := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      rootDot (finProdFinEquiv (m := 15) (n := 16) (b, k)) j =
        rootFirstCoefficientInt (rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (b, k)) j) := by
    intro b
    fin_cases b
    · exact fun k => root_first_table_block_0 k j
    · exact fun k => root_first_table_block_1 k j
    · exact fun k => root_first_table_block_2 k j
    · exact fun k => root_first_table_block_3 k j
    · exact fun k => root_first_table_block_4 k j
    · exact fun k => root_first_table_block_5 k j
    · exact fun k => root_first_table_block_6 k j
    · exact fun k => root_first_table_block_7 k j
    · exact fun k => root_first_table_block_8 k j
    · exact fun k => root_first_table_block_9 k j
    · exact fun k => root_first_table_block_10 k j
    · exact fun k => root_first_table_block_11 k j
    · exact fun k => root_first_table_block_12 k j
    · exact fun k => root_first_table_block_13 k j
    · exact fun k => root_first_table_block_14 k j
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi] using blocks b k

end Continuance.SourcePairFiltering
