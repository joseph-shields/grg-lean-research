import Continuance.ScheduledRecovery.Optimal
import Continuance.ScheduledRecovery.TrialDivision
import Continuance.ScheduledRecovery.RankSearchLoop
import Mathlib.Data.List.Find

/-!
# Source-shaped optimal-distance runner

For ordinary typed inputs, this computes distinct prime factors with the
proved trial loop, searches the first zero at each prime, takes the least rank
and applies the exact integer expression in the supplied `optimal_distance`.
The result equals the checked optimal consecutive-schedule distance. Python
object validation, caching and exception behavior are separate.
-/

namespace Continuance.ScheduledRecovery

/-- Search the same positive range and first-coordinate zero test as the supplied loop. -/
def boundedRankSearch (prime : ℕ) (coefficient : ZMod prime) : Option ℕ :=
  ((List.range (prime + 1)).map (· + 1)).find?
    (fun index => decide ((rankLoopPair coefficient index).1 = 0))

theorem bounded_rank_search_eq (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) :
    boundedRankSearch prime coefficient = some (samplingRank coefficient) := by
  have first := rank_loop_first_hit prime coefficient
  unfold boundedRankSearch
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using first.2.2.1, ?_⟩
  refine ⟨samplingRank coefficient - 1, ?_, ?_, ?_⟩
  · simp only [List.length_map, List.length_range]
    omega
  · simp only [List.getElem_map, List.getElem_range]
    omega
  · intro j earlier
    have jpositive : 1 ≤ j + 1 := by omega
    have jless : j + 1 < samplingRank coefficient := by omega
    have nonzero := first.2.2.2 (j + 1) jpositive jless
    simp only [List.getElem_map, List.getElem_range]
    simp [nonzero]


/-- Total typed rank value; the zero fallback is unreachable for listed prime factors. -/
def sourcePrimeRank (coefficient prime : ℕ) : ℕ :=
  (boundedRankSearch prime (coefficient : ZMod prime)).getD 0

theorem source_prime_rank_of_prime (coefficient prime : ℕ) [Fact prime.Prime] :
    sourcePrimeRank coefficient prime = samplingRank (coefficient : ZMod prime) := by
  simp [sourcePrimeRank, bounded_rank_search_eq]

/-- The factor-loop output mapped through the bounded source-shaped rank search. -/
def sourceRankList (modulus coefficient : ℕ) (admitted : 2 ≤ modulus) : List ℕ :=
  (trialPrimeFactors modulus 2 (by omega) (by omega)).map (sourcePrimeRank coefficient)

theorem source_prime_rank_factor {modulus : ℕ} (coefficient : ℕ)
    (factor : SchedulePrimeFactor modulus) :
    sourcePrimeRank coefficient factor.val = primeFieldRank coefficient factor := by
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  exact source_prime_rank_of_prime coefficient factor.val

/-- The ranks in the source list are exactly the mathematical prime-rank set. -/
theorem source_rank_list_mem_iff (modulus coefficient : ℕ) (admitted : 2 ≤ modulus)
    (rank : ℕ) :
    rank ∈ sourceRankList modulus coefficient admitted ↔
      rank ∈ primeSamplingRanks modulus coefficient := by
  simp only [sourceRankList, List.mem_map, primeSamplingRanks, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨prime, prime_mem, equals⟩
    have source_support := trial_prime_factors_support modulus 2
      (by omega) (by omega) (Or.inl rfl)
      (by intro p hp _; exact hp.two_le : factorsAtLeast modulus 2)
    have prime_in_factors : prime ∈ modulus.primeFactors := by
      rw [← source_support]
      exact List.mem_toFinset.mpr prime_mem
    let factor : SchedulePrimeFactor modulus := ⟨prime, prime_in_factors⟩
    refine ⟨factor, ?_⟩
    rw [← source_prime_rank_factor coefficient factor]
    exact equals
  · rintro ⟨factor, equals⟩
    refine ⟨factor.val, ?_, ?_⟩
    · rw [trial_prime_factors_exact modulus admitted]
      exact (Finset.mem_sort _).mpr factor.property
    · rw [source_prime_rank_factor coefficient factor]
      exact equals


/-- Source-shaped `min(rank_of_apparition(...))` on the proved factor list. -/
def sourceLeastRank (modulus coefficient : ℕ) (admitted : 2 ≤ modulus) : ℕ :=
  (sourceRankList modulus coefficient admitted).minimum.getD 0

theorem source_least_rank_eq (modulus coefficient : ℕ) (admitted : 2 ≤ modulus) :
    sourceLeastRank modulus coefficient admitted =
      leastPrimeSamplingRank modulus coefficient := by
  obtain ⟨factor, least⟩ := exists_least_prime_sampling_rank modulus coefficient admitted
  have member : leastPrimeSamplingRank modulus coefficient ∈
      sourceRankList modulus coefficient admitted :=
    (source_rank_list_mem_iff modulus coefficient admitted _).mpr ⟨factor, least⟩
  have lower : ∀ rank ∈ sourceRankList modulus coefficient admitted,
      leastPrimeSamplingRank modulus coefficient ≤ rank := by
    intro rank rank_mem
    obtain ⟨factor, equals⟩ :=
      (source_rank_list_mem_iff modulus coefficient admitted rank).mp rank_mem
    rw [← equals]
    exact least_prime_sampling_rank_le modulus coefficient factor
  have min_eq : (sourceRankList modulus coefficient admitted).minimum =
      (leastPrimeSamplingRank modulus coefficient : WithTop ℕ) :=
    List.minimum_eq_coe_iff.mpr ⟨member, lower⟩
  unfold sourceLeastRank
  rw [min_eq]
  rfl

/-- The exact source arithmetic, including `(m+z-1)//z`. -/
def sourceOptimalDistance (count modulus coefficient : ℕ) (admitted : 2 ≤ modulus) : ℕ :=
  let rank := sourceLeastRank modulus coefficient admitted
  count - (count + rank - 1) / rank

/-- The source-shaped result equals the checked consecutive-schedule optimum. -/
theorem source_optimal_distance_eq (count modulus coefficient start : ℕ)
    [NeZero modulus] (count_positive : 0 < count) (admitted : 2 ≤ modulus) :
    sourceOptimalDistance count modulus coefficient admitted =
      scheduleStateDistance modulus coefficient (consecutiveTimes start count) := by
  rw [consecutive_schedule_optimal modulus coefficient start count count_positive admitted]
  simp only [sourceOptimalDistance, source_least_rank_eq]
  rw [Nat.ceilDiv_eq_add_pred_div]

end Continuance.ScheduledRecovery
