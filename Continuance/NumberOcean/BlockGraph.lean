import Continuance.NumberOcean.WordRecovery
import Mathlib.Data.Nat.Log

/-!
# Determinism of a projected block graph

Source: PUB01, Corollary 7. The set of canonical states is invariant under one
whole-block successor, and graph determinism means that a current word fixes
its successor word among states of that set.
-/

namespace Continuance.NumberOcean

/-- Every state in `states` stays there after one complete block. -/
def BlockInvariant (modulus base width : ℕ) (states : Set (Fin modulus)) : Prop :=
  ∀ state ∈ states, wordSuccessor modulus base width state ∈ states

/-- A projected word vertex has one well-defined successor word. -/
def BlockGraphDeterministic (modulus base width : ℕ)
    (states : Set (Fin modulus)) : Prop :=
  ∀ first ∈ states, ∀ second ∈ states,
    wordValue modulus base width first = wordValue modulus base width second →
      wordValue modulus base width (wordSuccessor modulus base width first) =
        wordValue modulus base width (wordSuccessor modulus base width second)

/-- Determinism and invariance propagate equal words along both whole-block orbits. -/
theorem block_graph_future_words_equal (modulus base width : ℕ)
    (states : Set (Fin modulus)) (hinvariant : BlockInvariant modulus base width states)
    (hdet : BlockGraphDeterministic modulus base width states)
    {first second : Fin modulus} (hfirst : first ∈ states)
    (hsecond : second ∈ states)
    (hword : wordValue modulus base width first = wordValue modulus base width second) :
    ∀ steps : ℕ,
      wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] first) =
        wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] second) := by
  have htrajectory : ∀ steps : ℕ,
      ((wordSuccessor modulus base width)^[steps] first ∈ states) ∧
      ((wordSuccessor modulus base width)^[steps] second ∈ states) ∧
      wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] first) =
        wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] second) := by
    intro steps
    induction steps with
    | zero => simpa using And.intro hfirst (And.intro hsecond hword)
    | succ steps ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨hinvariant _ ih.1, hinvariant _ ih.2.1,
          hdet _ ih.1 _ ih.2.1 ih.2.2⟩
  intro steps
  exact (htrajectory steps).2.2

/-- Equal words at every whole-block time imply equal longer quotient words. -/
theorem higher_word_of_equal_future_blocks (modulus base width : ℕ)
    (first second : Fin modulus)
    (hall : ∀ steps : ℕ,
      wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] first) =
        wordValue modulus base width
          ((wordSuccessor modulus base width)^[steps] second))
    (blocks : ℕ) :
    emittedQuotient modulus ((base ^ width) ^ blocks) first.val =
      emittedQuotient modulus ((base ^ width) ^ blocks) second.val := by
  induction blocks generalizing first second with
  | zero =>
      simp [emittedQuotient, Nat.div_eq_of_lt first.isLt,
        Nat.div_eq_of_lt second.isLt]
  | succ blocks ih =>
      have hfirst : wordValue modulus base width first =
          wordValue modulus base width second := by simpa using hall 0
      have htail : ∀ steps : ℕ,
          wordValue modulus base width
              ((wordSuccessor modulus base width)^[steps]
                (wordSuccessor modulus base width first)) =
            wordValue modulus base width
              ((wordSuccessor modulus base width)^[steps]
                (wordSuccessor modulus base width second)) := by
        intro steps
        simpa only [Function.iterate_succ_apply] using hall (steps + 1)
      have hnext := ih (wordSuccessor modulus base width first)
        (wordSuccessor modulus base width second) htail
      have hmod : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) first.isLt
      calc
        emittedQuotient modulus ((base ^ width) ^ (blocks + 1)) first.val =
            (base ^ width) ^ blocks * wordValue modulus base width first +
              emittedQuotient modulus ((base ^ width) ^ blocks)
                (wordSuccessor modulus base width first).val := by
                  simpa [pow_succ, wordValue, wordSuccessor] using
                    emitted_quotient_composition modulus
                      ((base ^ width) ^ blocks) (base ^ width) first.val hmod
        _ = (base ^ width) ^ blocks * wordValue modulus base width second +
              emittedQuotient modulus ((base ^ width) ^ blocks)
                (wordSuccessor modulus base width second).val := by
                  rw [hfirst, hnext]
        _ = emittedQuotient modulus ((base ^ width) ^ (blocks + 1)) second.val := by
                  simpa [pow_succ, wordValue, wordSuccessor] using
                    (emitted_quotient_composition modulus
                      ((base ^ width) ^ blocks) (base ^ width) second.val hmod).symm

/-- The source Corollary 7, including the positive block-width hypothesis. -/
theorem block_graph_deterministic_iff_injective (modulus base width : ℕ)
    (hbase : 1 < base) (hwidth : 0 < width)
    (states : Set (Fin modulus)) (hinvariant : BlockInvariant modulus base width states) :
    BlockGraphDeterministic modulus base width states ↔
      Set.InjOn (wordValue modulus base width) states := by
  constructor
  · intro hdet first hfirst second hsecond hword
    let blocks := Nat.clog (base ^ width) modulus
    have hblock : 1 < base ^ width := Nat.one_lt_pow hwidth.ne' hbase
    have hspan : modulus ≤ (base ^ width) ^ blocks := Nat.le_pow_clog hblock modulus
    have hfuture := block_graph_future_words_equal modulus base width states
      hinvariant hdet hfirst hsecond hword
    have hlong := higher_word_of_equal_future_blocks modulus base width
      first second hfuture blocks
    exact word_injective_of_span modulus ((base ^ width) ^ blocks) hspan hlong
  · intro hinj first hfirst second hsecond hword
    have hsame := hinj hfirst hsecond hword
    rw [hsame]

end Continuance.NumberOcean
