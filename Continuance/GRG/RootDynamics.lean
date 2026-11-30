import Continuance.GRG.RootCompletion
import Continuance.GRG.RetainedOccurrence

/-! # T5 on the actual doubled eight-coordinate root carrier -/

namespace Continuance.GRG

open scoped BigOperators
open Continuance.SourcePairFiltering

def rootQuarterTurn (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![-v 1, v 0, -v 3, v 2, -v 5, v 4, -v 7, v 6]

theorem root_quarter_turn_norm (v : Fin 8 → ℤ) :
    integerSquaredNorm (rootQuarterTurn v) = integerSquaredNorm v := by
  simp [integerSquaredNorm, rootQuarterTurn, Fin.sum_univ_succ]
  ring

theorem root_quarter_turn_lattice (v : Fin 8 → ℤ) (hv : IsDoubledE8 v) :
    IsDoubledE8 (rootQuarterTurn v) := by
  rcases hv with ⟨hparity, hsum⟩
  have hmod : ∀ k : Fin 8, rootQuarterTurn v k % 2 =
      v ((![1, 0, 3, 2, 5, 4, 7, 6] : Fin 8 → Fin 8) k) % 2 := by
    intro k
    fin_cases k <;> simp [rootQuarterTurn, Int.neg_emod_two]
  constructor
  · rcases hparity with heven | hodd
    · left; intro k; rw [hmod]; exact heven _
    · right; intro k; rw [hmod]; exact hodd _
  · simp [Fin.sum_univ_succ] at hsum
    simp [rootQuarterTurn, Fin.sum_univ_succ]
    rcases hparity with heven | hodd
    all_goals
      have h1 := ‹∀ k, v k % 2 = _› (1 : Fin 8)
      have h3 := ‹∀ k, v k % 2 = _› (3 : Fin 8)
      have h5 := ‹∀ k, v k % 2 = _› (5 : Fin 8)
      have h7 := ‹∀ k, v k % 2 = _› (7 : Fin 8)
      omega

theorem root_quarter_turn_closed (i : Fin 240) :
    ∃ j : Fin 240, rootCoord j = rootQuarterTurn (rootCoord i) :=
  standard_root_exhaustion _
    (root_quarter_turn_lattice _ (existing_root_is_shortest i).1)
    (by rw [root_quarter_turn_norm]; exact (existing_root_is_shortest i).2)

theorem four_root_quarter_turns (v : Fin 8 → ℤ) :
    rootQuarterTurn (rootQuarterTurn (rootQuarterTurn (rootQuarterTurn v))) = v := by
  funext k
  fin_cases k <;> simp [rootQuarterTurn]

theorem four_root_turns_retain_four (v : Fin 8 → ℤ) :
    retainedContinuation (fun _ : Unit => rootQuarterTurn) [(), (), (), ()] (v, 0) =
      (v, 4) := by
  change (rootQuarterTurn (rootQuarterTurn (rootQuarterTurn (rootQuarterTurn v))), 4) = _
  rw [four_root_quarter_turns]

end Continuance.GRG
