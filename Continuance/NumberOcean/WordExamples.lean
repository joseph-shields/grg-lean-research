import Continuance.NumberOcean.WordRecovery

/-!
# Exact examples after PUB01 Theorem 5

The modulo-12 pair contrasts simultaneous readings with their composition.
The modulo-843 pair witnesses equal present words but distinct futures.
-/

namespace Continuance.NumberOcean

/-- The first scalar reading has exactly four values. -/
theorem modulo12_first_image_card :
    (Finset.univ.image (fun state : ZMod 12 => (3 : ZMod 12) * state)).card = 4 := by
  decide

/-- The second scalar reading has exactly three values. -/
theorem modulo12_second_image_card :
    (Finset.univ.image (fun state : ZMod 12 => (4 : ZMod 12) * state)).card = 3 := by
  decide

/-- Subtracting the two readings recovers every state. -/
theorem modulo12_joint_recovery (state : ZMod 12) :
    (4 : ZMod 12) * state - (3 : ZMod 12) * state = state := by
  ring

/-- The paired simultaneous reading is injective. -/
theorem modulo12_joint_injective :
    Function.Injective (fun state : ZMod 12 =>
      ((3 : ZMod 12) * state, (4 : ZMod 12) * state)) := by
  intro first second heq
  have hfirst := congrArg Prod.fst heq
  have hsecond := congrArg Prod.snd heq
  simp only at hfirst hsecond
  calc
    first = 4 * first - 3 * first := (modulo12_joint_recovery first).symm
    _ = 4 * second - 3 * second := by rw [hfirst, hsecond]
    _ = second := modulo12_joint_recovery second

/-- Composing the two multipliers erases every state. -/
theorem modulo12_composed_zero (state : ZMod 12) :
    (3 : ZMod 12) * (4 * state) = 0 := by
  calc
    (3 : ZMod 12) * (4 * state) = (12 : ZMod 12) * state := by ring
    _ = 0 := by
      have hzero : (12 : ZMod 12) = 0 := by decide
      rw [hzero, zero_mul]

/-- The two given states print the same present two-digit word. -/
theorem modulo843_same_two_digit_word :
    wordValue 843 10 2 (⟨179, by decide⟩ : Fin 843) = 21 ∧
      wordValue 843 10 2 (⟨185, by decide⟩ : Fin 843) = 21 := by
  decide

/-- Their next two-digit words are the two printed values. -/
theorem modulo843_next_two_digit_words :
    wordValue 843 10 2
        (wordSuccessor 843 10 2 (⟨179, by decide⟩ : Fin 843)) = 23 ∧
      wordValue 843 10 2
        (wordSuccessor 843 10 2 (⟨185, by decide⟩ : Fin 843)) = 94 := by
  decide

/-- Their present three-digit words are the two printed values. -/
theorem modulo843_three_digit_words :
    wordValue 843 10 3 (⟨179, by decide⟩ : Fin 843) = 212 ∧
      wordValue 843 10 3 (⟨185, by decide⟩ : Fin 843) = 219 := by
  decide

/-- Equal present words can conceal different next words. -/
theorem modulo843_hidden_future_witness :
    wordValue 843 10 2 (⟨179, by decide⟩ : Fin 843) =
        wordValue 843 10 2 (⟨185, by decide⟩ : Fin 843) ∧
      wordValue 843 10 2
          (wordSuccessor 843 10 2 (⟨179, by decide⟩ : Fin 843)) ≠
        wordValue 843 10 2
          (wordSuccessor 843 10 2 (⟨185, by decide⟩ : Fin 843)) := by
  constructor
  · exact modulo843_same_two_digit_word.1.trans
      modulo843_same_two_digit_word.2.symm
  · rw [modulo843_next_two_digit_words.1, modulo843_next_two_digit_words.2]
    decide

end Continuance.NumberOcean
