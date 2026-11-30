import Continuance.SourcePairFiltering.RootDiagonalBlock00
import Continuance.SourcePairFiltering.RootDiagonalBlock01
import Continuance.SourcePairFiltering.RootDiagonalBlock02
import Continuance.SourcePairFiltering.RootDiagonalBlock03
import Continuance.SourcePairFiltering.RootDiagonalBlock04
import Continuance.SourcePairFiltering.RootDiagonalBlock05
import Continuance.SourcePairFiltering.RootDiagonalBlock06
import Continuance.SourcePairFiltering.RootDiagonalBlock07
import Continuance.SourcePairFiltering.RootDiagonalBlock08
import Continuance.SourcePairFiltering.RootDiagonalBlock09
import Continuance.SourcePairFiltering.RootDiagonalBlock10
import Continuance.SourcePairFiltering.RootDiagonalBlock11
import Continuance.SourcePairFiltering.RootDiagonalBlock12
import Continuance.SourcePairFiltering.RootDiagonalBlock13
import Continuance.SourcePairFiltering.RootDiagonalBlock14
import Mathlib.Tactic.FinCases

/-! Class zero is precisely the diagonal on the supplied 240-root list. -/

namespace Continuance.SourcePairFiltering

theorem root_relation_zero_iff_eq (i j : Fin 240) :
    rootRelation i j = 0 ↔ i = j := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      rootRelation (finProdFinEquiv (m := 15) (n := 16) (b, k)) j = 0 ↔
      finProdFinEquiv (m := 15) (n := 16) (b, k) = j := by
    intro b
    fin_cases b
    · exact fun k => root_diagonal_block_0 k j
    · exact fun k => root_diagonal_block_1 k j
    · exact fun k => root_diagonal_block_2 k j
    · exact fun k => root_diagonal_block_3 k j
    · exact fun k => root_diagonal_block_4 k j
    · exact fun k => root_diagonal_block_5 k j
    · exact fun k => root_diagonal_block_6 k j
    · exact fun k => root_diagonal_block_7 k j
    · exact fun k => root_diagonal_block_8 k j
    · exact fun k => root_diagonal_block_9 k j
    · exact fun k => root_diagonal_block_10 k j
    · exact fun k => root_diagonal_block_11 k j
    · exact fun k => root_diagonal_block_12 k j
    · exact fun k => root_diagonal_block_13 k j
    · exact fun k => root_diagonal_block_14 k j
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi] using blocks b k

end Continuance.SourcePairFiltering
