import Continuance.SourcePairFiltering.ClassInverse

/-!
# PUB04 Proposition 4.2: individually pure class preparations

The source's five-by-five response table is exact finite data. This
module treats its class-probability inverse, nonnegative interval and
four displayed endpoints without invoking the unproved binding to the
240-root graph projectors.
-/

namespace Continuance.SourcePairFiltering

/-- The source formula p_s = w_s (1 + γ c_l(s)/d_l). -/
noncomputable def rootPureProbability (l : Fin 5) (amplitude : ℝ)
    (s : Fin 5) : ℝ :=
  rootClassWeight s *
    (1 + amplitude * rootClassCoefficient l s / rootSectorRank l)

/-- The square response table has the exact dual-column identity. -/
theorem root_class_dual_identity (s t : Fin 5) :
    rootClassWeight s *
      (∑ l : Fin 5,
        rootClassCoefficient l s * rootClassCoefficient l t /
          rootSectorRank l) =
    if s = t then 1 else 0 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [rootClassWeight, rootClassPopulation, rootClassCoefficient,
      rootSectorRank, Fin.sum_univ_five]

/-- Every class probability vector is recovered from its five
coefficient moments, with no nonnegativity assumption. -/
theorem root_class_probabilities_from_moments
    (probability : Fin 5 → ℝ) (s : Fin 5) :
    (∑ l : Fin 5,
      (∑ t : Fin 5, probability t * rootClassCoefficient l t) *
        (rootClassWeight s * rootClassCoefficient l s /
          rootSectorRank l)) = probability s := by
  fin_cases s <;>
    norm_num [rootClassWeight, rootClassPopulation,
      rootClassCoefficient, rootSectorRank, Fin.sum_univ_five] <;> ring

/-- A probability vector with response F₀ + γ F_l for every
spectral coefficient vector must equal the source formula. -/
theorem root_pure_probability_unique
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (amplitude : ℝ) (probability : Fin 5 → ℝ)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ s : Fin 5, probability s *
        classResponse rootClassCoefficient spectral s) =
        spectral 0 + amplitude * spectral l) :
    probability = rootPureProbability l amplitude := by
  funext s
  have moments (m : Fin 5) :
      (∑ t : Fin 5, probability t * rootClassCoefficient m t) =
      (if m = 0 then 1 else 0) +
        amplitude * (if m = l then 1 else 0) := by
    let basis : Fin 5 → ℝ := fun q => if q = m then 1 else 0
    have h := response basis
    simpa [basis, classResponse, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_ite_eq', eq_comm] using h
  calc
    probability s =
        ∑ m : Fin 5,
          (∑ t : Fin 5, probability t * rootClassCoefficient m t) *
            (rootClassWeight s * rootClassCoefficient m s /
              rootSectorRank m) :=
      (root_class_probabilities_from_moments probability s).symm
    _ = rootPureProbability l amplitude s := by
      simp_rw [moments]
      fin_cases l <;> fin_cases s <;>
        norm_num [rootPureProbability, rootClassWeight,
          rootClassPopulation, rootClassCoefficient,
          rootSectorRank, Fin.sum_univ_five] at * <;> ring

/-- The constructed class law really has the requested response for
every spectral coefficient vector, not just for one measured vector. -/
theorem root_pure_probability_response
    (l : Fin 5) (selected_nonzero : l ≠ 0) (amplitude : ℝ)
    (spectral : Fin 5 → ℝ) :
    (∑ s : Fin 5, rootPureProbability l amplitude s *
      classResponse rootClassCoefficient spectral s) =
        spectral 0 + amplitude * spectral l := by
  fin_cases l <;>
    norm_num [rootPureProbability, rootClassWeight,
      rootClassPopulation, rootClassCoefficient, rootSectorRank,
      classResponse, Fin.sum_univ_five] at * <;> ring

/-- Every nonconstant pure preparation has total probability one,
independently of its amplitude. -/
theorem root_pure_probability_normalized
    (l : Fin 5) (selected_nonzero : l ≠ 0) (amplitude : ℝ) :
    (∑ s : Fin 5, rootPureProbability l amplitude s) = 1 := by
  fin_cases l <;>
    norm_num [rootPureProbability, rootClassWeight,
      rootClassPopulation, rootClassCoefficient, rootSectorRank,
      Fin.sum_univ_five] at * <;> ring

/-- The four source upper endpoints in level order 28, 48, 58, 60. -/
def rootPureUpper : Fin 5 → ℝ := ![0, 1, 7, 1, 14]

/-- Minimum entry in each source table row. The zero row is included
only to make this a total finite function. -/
def rootClassMinimum : Fin 5 → ℝ := ![1, -8, -5, -112, -6]

theorem root_class_minimum_correct (l : Fin 5) (selected_nonzero : l ≠ 0) :
    (∀ s : Fin 5, rootClassMinimum l ≤ rootClassCoefficient l s) ∧
    (∃ s : Fin 5, rootClassCoefficient l s = rootClassMinimum l) := by
  fin_cases l
  · exact False.elim (selected_nonzero rfl)
  · constructor
    · intro s; fin_cases s <;>
        norm_num [rootClassMinimum, rootClassCoefficient]
    · exact ⟨4, by norm_num [rootClassMinimum, rootClassCoefficient]⟩
  · constructor
    · intro s; fin_cases s <;>
        norm_num [rootClassMinimum, rootClassCoefficient]
    · exact ⟨2, by norm_num [rootClassMinimum, rootClassCoefficient]⟩
  · constructor
    · intro s; fin_cases s <;>
        norm_num [rootClassMinimum, rootClassCoefficient]
    · exact ⟨4, by norm_num [rootClassMinimum, rootClassCoefficient]⟩
  · constructor
    · intro s; fin_cases s <;>
        norm_num [rootClassMinimum, rootClassCoefficient]
    · exact ⟨1, by norm_num [rootClassMinimum, rootClassCoefficient]⟩

theorem root_pure_upper_is_negative_rank_over_minimum
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    rootPureUpper l = -rootSectorRank l / rootClassMinimum l := by
  fin_cases l <;>
    norm_num [rootPureUpper, rootSectorRank, rootClassMinimum] at *

/-- Exact feasibility of every one of the five class probabilities. -/
theorem root_pure_probability_feasible_iff
    (l : Fin 5) (selected_nonzero : l ≠ 0) (amplitude : ℝ) :
    (∀ s : Fin 5, 0 ≤ rootPureProbability l amplitude s) ↔
      -1 ≤ amplitude ∧ amplitude ≤ rootPureUpper l := by
  fin_cases l
  · exact False.elim (selected_nonzero rfl)
  all_goals
    simp only [Fin.forall_fin_succ]
    norm_num [rootPureProbability, rootPureUpper, rootClassWeight,
      rootClassPopulation, rootClassCoefficient, rootSectorRank]
    constructor
    · intro h
      rcases h with ⟨h0, h1, h2, h3⟩
      first
      | rcases h3 with ⟨h3, h4⟩
        constructor <;> nlinarith [h0, h1, h2, h3, h4]
      | constructor <;> nlinarith [h0, h1, h2, h3]
    · rintro ⟨lo, hi⟩
      repeat' constructor
      all_goals nlinarith

/-- PUB04 Proposition 4.2 with the exact printed table: the source
formula is the unique response-selecting class vector and its
nonnegative normalized instances exist exactly on the four intervals. -/
theorem individually_pure_preparations
    (l : Fin 5) (selected_nonzero : l ≠ 0) (amplitude : ℝ) :
    (∀ probability : Fin 5 → ℝ,
      (∀ spectral : Fin 5 → ℝ,
        (∑ s : Fin 5, probability s *
          classResponse rootClassCoefficient spectral s) =
            spectral 0 + amplitude * spectral l) →
      probability = rootPureProbability l amplitude) ∧
    (∀ spectral : Fin 5 → ℝ,
      (∑ s : Fin 5, rootPureProbability l amplitude s *
        classResponse rootClassCoefficient spectral s) =
          spectral 0 + amplitude * spectral l) ∧
    ((∑ s : Fin 5, rootPureProbability l amplitude s) = 1) ∧
    ((∀ s : Fin 5, 0 ≤ rootPureProbability l amplitude s) ↔
      -1 ≤ amplitude ∧
        amplitude ≤ -rootSectorRank l / rootClassMinimum l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro probability response
    exact root_pure_probability_unique l selected_nonzero amplitude
      probability response
  · intro spectral
    exact root_pure_probability_response l selected_nonzero amplitude spectral
  · exact root_pure_probability_normalized l selected_nonzero amplitude
  · rw [← root_pure_upper_is_negative_rank_over_minimum l selected_nonzero]
    exact root_pure_probability_feasible_iff l selected_nonzero amplitude

end Continuance.SourcePairFiltering
