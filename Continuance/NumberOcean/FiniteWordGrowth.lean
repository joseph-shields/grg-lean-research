import Continuance.NumberOcean.BlockGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! # Word-count growth on a finite remainder carrier

Source: frozen PUB01 line 356, following Corollary 7. Distinct actual words
are the image of the source state set under the proved wordValue map. -/

namespace Continuance.NumberOcean

/-- Finite representation of an arbitrary subset of canonical states. -/
noncomputable def carrierFinset (modulus : ℕ) (states : Set (Fin modulus)) :
    Finset (Fin modulus) := by
  classical
  exact Finset.univ.filter (· ∈ states)

/-- Every distinct word actually attained by a source state at one width. -/
noncomputable def attainedWords (modulus base width : ℕ)
    (states : Set (Fin modulus)) : Finset ℕ :=
  (carrierFinset modulus states).image (wordValue modulus base width)

theorem mem_carrierFinset_iff (modulus : ℕ) (states : Set (Fin modulus))
    (state : Fin modulus) :
    state ∈ carrierFinset modulus states ↔ state ∈ states := by
  classical
  simp [carrierFinset]

theorem mem_attainedWords_iff (modulus base width : ℕ)
    (states : Set (Fin modulus)) (word : ℕ) :
    word ∈ attainedWords modulus base width states ↔
      ∃ state ∈ states, wordValue modulus base width state = word := by
  classical
  simp [attainedWords, mem_carrierFinset_iff, eq_comm]

theorem attained_words_card_pos (modulus base width : ℕ)
    (states : Set (Fin modulus)) (hstates : states.Nonempty) :
    0 < (attainedWords modulus base width states).card := by
  obtain ⟨state, hstate⟩ := hstates
  apply Finset.card_pos.mpr
  exact ⟨wordValue modulus base width state,
    (mem_attainedWords_iff modulus base width states _).mpr ⟨state, hstate, rfl⟩⟩

/-- No source state contributes more than one distinct width-k word. -/
theorem attained_words_card_le (modulus base width : ℕ)
    (states : Set (Fin modulus)) :
    (attainedWords modulus base width states).card ≤ (carrierFinset modulus states).card := by
  unfold attainedWords
  exact Finset.card_image_le

/-- The source logarithmic word count divided by the width. -/
noncomputable def finiteWordGrowthRate (modulus base : ℕ)
    (states : Set (Fin modulus)) (width : ℕ) : ℝ :=
  Real.log (attainedWords modulus base width states).card / width

/-- On a nonempty finite carrier the word count is positive and uniformly bounded. -/
theorem finite_word_growth_tendsto_zero (modulus base : ℕ)
    (states : Set (Fin modulus)) (hstates : states.Nonempty) :
    Filter.Tendsto (finiteWordGrowthRate modulus base states)
      Filter.atTop (nhds 0) := by
  unfold finiteWordGrowthRate
  apply tendsto_bdd_div_atTop_nhds_zero
  · exact Filter.Eventually.of_forall (fun width => Real.log_natCast_nonneg _)
  · apply Filter.Eventually.of_forall
    intro width
    change Real.log ((attainedWords modulus base width states).card : ℝ) ≤
      Real.log ((carrierFinset modulus states).card : ℝ)
    have hcount := attained_words_card_le modulus base width states
    have hpositive := attained_words_card_pos modulus base width states hstates
    apply Real.log_le_log
    · exact_mod_cast hpositive
    · exact_mod_cast hcount
  · exact tendsto_natCast_atTop_atTop

/-- The exact limsup in the source is zero. -/
theorem finite_word_growth_limsup_zero (modulus base : ℕ)
    (states : Set (Fin modulus)) (hstates : states.Nonempty) :
    Filter.limsup (finiteWordGrowthRate modulus base states) Filter.atTop = 0 :=
  (finite_word_growth_tendsto_zero modulus base states hstates).limsup_eq

end Continuance.NumberOcean
