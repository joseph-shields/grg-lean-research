import Continuance.ScheduledRecovery.Radical
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Floor.Div

/-!
# Optimal acquisition schedules

PUB02 Theorem 5.1. The minimum prime sampling rank controls the best
separation available from a fixed number of distinct acquisitions.
-/

namespace Continuance.ScheduledRecovery

open Matrix

/-- The actual prime-field rank at one divisor of the modulus. -/
noncomputable def primeFieldRank {modulus : ℕ} (coefficient : ℕ)
    (factor : SchedulePrimeFactor modulus) : ℕ :=
  letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  samplingRank (coefficient : ZMod factor.val)

/-- Set of the actual projective ranks at prime factors of the modulus. -/
def primeSamplingRanks (modulus coefficient : ℕ) : Set ℕ :=
  {rank | ∃ factor : SchedulePrimeFactor modulus, primeFieldRank coefficient factor = rank}

/-- The paper's least prime sampling rank. -/
noncomputable def leastPrimeSamplingRank (modulus coefficient : ℕ) : ℕ :=
  sInf (primeSamplingRanks modulus coefficient)

/-- An admitted modulus has an actual prime-rank minimizer. -/
theorem exists_least_prime_sampling_rank (modulus coefficient : ℕ)
    (admitted : 2 ≤ modulus) :
    ∃ factor : SchedulePrimeFactor modulus,
      primeFieldRank coefficient factor = leastPrimeSamplingRank modulus coefficient := by
  let : Nonempty (SchedulePrimeFactor modulus) :=
    schedule_prime_factor_nonempty modulus admitted
  let factor := Classical.choice (inferInstance : Nonempty (SchedulePrimeFactor modulus))
  have ranks_nonempty : (primeSamplingRanks modulus coefficient).Nonempty :=
    ⟨primeFieldRank coefficient factor, factor, rfl⟩
  have member : leastPrimeSamplingRank modulus coefficient ∈
      primeSamplingRanks modulus coefficient := by
    change sInf (primeSamplingRanks modulus coefficient) ∈ primeSamplingRanks modulus coefficient
    exact Nat.sInf_mem ranks_nonempty
  obtain ⟨factor, equals⟩ := member
  exact ⟨factor, equals⟩

/-- Every prime rank is at least the paper's least rank. -/
theorem least_prime_sampling_rank_le (modulus coefficient : ℕ)
    (factor : SchedulePrimeFactor modulus) :
    leastPrimeSamplingRank modulus coefficient ≤ primeFieldRank coefficient factor := by
  exact Nat.sInf_le (show primeFieldRank coefficient factor ∈
    primeSamplingRanks modulus coefficient from ⟨factor, rfl⟩)

/-- The least rank is positive and has at least two projective directions. -/
theorem least_prime_sampling_rank_two_le (modulus coefficient : ℕ)
    (admitted : 2 ≤ modulus) : 2 ≤ leastPrimeSamplingRank modulus coefficient := by
  obtain ⟨factor, minimum⟩ := exists_least_prime_sampling_rank modulus coefficient admitted
  rw [← minimum]
  exact (letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
    sampling_rank_lower_bound (coefficient : ZMod factor.val))

/-- The largest prime-field acquisition class reaches the ceiling average. -/
theorem prime_largest_bucket_ge_ceiling {Index : Type*} [Fintype Index]
    (prime : ℕ) [Fact prime.Prime] (coefficient : ZMod prime) (times : Index → ℕ) :
    Fintype.card Index ⌈/⌉ samplingRank coefficient ≤
      largestAcquisitionBucket coefficient times := by
  classical
  let rank := samplingRank coefficient
  have rank_pos : 0 < rank := sampling_rank_positive coefficient
  let ceiling := Fintype.card Index ⌈/⌉ rank
  by_cases empty : Fintype.card Index = 0
  · simp [empty]
  have total_pos : 0 < Fintype.card Index := Nat.pos_of_ne_zero empty
  have ceiling_pos : 0 < ceiling := by
    by_contra not_positive
    have zero : ceiling = 0 := Nat.eq_zero_of_not_pos not_positive
    have impossible : Fintype.card Index ≤ rank * 0 :=
      (ceilDiv_le_iff_le_mul rank_pos).mp (by omega : ceiling ≤ 0)
    omega
  have strict : rank * (ceiling - 1) < Fintype.card Index := by
    by_contra not_less
    have bound : Fintype.card Index ≤ rank * (ceiling - 1) := Nat.le_of_not_gt not_less
    have too_small : ceiling ≤ ceiling - 1 :=
      (ceilDiv_le_iff_le_mul rank_pos).mpr bound
    omega
  let residueOf : Index → Fin rank := fun index =>
    ⟨times index % rank, Nat.mod_lt _ rank_pos⟩
  obtain ⟨residue, _, many⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (f := residueOf)
      (fun _ _ => Finset.mem_univ _) (by simpa only [Finset.card_univ, Fintype.card_fin] using strict)
  have same_count : (Finset.univ.filter (fun index => residueOf index = residue)).card =
      acquisitionBucket coefficient times residue.val := by
    apply congrArg Finset.card
    ext index
    simp [residueOf, rank, Fin.ext_iff]
  rw [same_count] at many
  have lower : ceiling ≤ acquisitionBucket coefficient times residue.val := by omega
  exact lower.trans (acquisition_bucket_le_largest coefficient times residue)

/-- Consecutive acquisition indices starting at any nonnegative time. -/
def consecutiveTimes (start count : ℕ) (index : Fin count) : ℕ := start + index.val

/-- The displayed acquisition list is strictly increasing and therefore distinct. -/
theorem consecutive_times_strictMono (start count : ℕ) :
    StrictMono (consecutiveTimes start count) := by
  intro first second earlier
  exact Nat.add_lt_add_left earlier start

/-- No two positions in the consecutive schedule repeat an acquisition time. -/
theorem consecutive_times_injective (start count : ℕ) :
    Function.Injective (consecutiveTimes start count) :=
  (consecutive_times_strictMono start count).injective

/-- A residue class in a consecutive block contains at most the ceiling average. -/
theorem consecutive_residue_bucket_le_ceiling (start count rank residue : ℕ)
    (rank_pos : 0 < rank) :
    (Finset.univ.filter (fun index : Fin count =>
      consecutiveTimes start count index % rank = residue)).card ≤ count ⌈/⌉ rank := by
  classical
  let selected : Finset (Fin count) := Finset.univ.filter (fun index =>
    consecutiveTimes start count index % rank = residue)
  let quotient : Fin count → ℕ := fun index => index.val / rank
  have quotient_injective : Set.InjOn quotient selected := by
    intro first first_member second second_member same_quotient
    have first_residue : (start + first.val) % rank = residue :=
      (Finset.mem_filter.mp first_member).2
    have second_residue : (start + second.val) % rank = residue :=
      (Finset.mem_filter.mp second_member).2
    have same_mod : first.val % rank = second.val % rank :=
      Nat.ModEq.add_left_cancel' start (first_residue.trans second_residue.symm)
    change first.val / rank = second.val / rank at same_quotient
    apply Fin.ext
    calc
      first.val = first.val % rank + rank * (first.val / rank) := (Nat.mod_add_div _ _).symm
      _ = second.val % rank + rank * (second.val / rank) := by rw [same_mod, same_quotient]
      _ = second.val := Nat.mod_add_div _ _
  have ceiling_covers : count ≤ rank * (count ⌈/⌉ rank) :=
    (ceilDiv_le_iff_le_mul rank_pos).mp le_rfl
  have quotient_range : selected.image quotient ⊆ Finset.range (count ⌈/⌉ rank) := by
    intro value member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    rw [Finset.mem_range]
    exact (Nat.div_lt_iff_lt_mul rank_pos).mpr (lt_of_lt_of_le index.isLt (by
      simpa only [Nat.mul_comm] using ceiling_covers))
  change selected.card ≤ count ⌈/⌉ rank
  calc
    selected.card = (selected.image quotient).card := (Finset.card_image_of_injOn quotient_injective).symm
    _ ≤ (Finset.range (count ⌈/⌉ rank)).card := Finset.card_le_card quotient_range
    _ = count ⌈/⌉ rank := Finset.card_range _

/-- Every prime's largest class in a consecutive block meets the balanced ceiling. -/
theorem consecutive_largest_bucket_le_ceiling
    (prime : ℕ) [Fact prime.Prime] (coefficient : ZMod prime) (start count : ℕ) :
    largestAcquisitionBucket coefficient (consecutiveTimes start count) ≤
      count ⌈/⌉ samplingRank coefficient := by
  apply Finset.sup_le
  intro residue _
  change acquisitionBucket coefficient (consecutiveTimes start count) residue.val ≤ _
  exact consecutive_residue_bucket_le_ceiling start count
    (samplingRank coefficient) residue.val (sampling_rank_positive coefficient)

/-- Some actual prime factor forces the ceiling-sized class at the least rank. -/
theorem global_bucket_ge_least_ceiling {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    Fintype.card Index ⌈/⌉ leastPrimeSamplingRank modulus coefficient ≤
      largestPrimeAcquisitionBucket modulus coefficient times := by
  obtain ⟨factor, minimum⟩ := exists_least_prime_sampling_rank modulus coefficient admitted
  have local_bound : Fintype.card Index ⌈/⌉ primeFieldRank coefficient factor ≤
      primeFactorBucket coefficient times factor :=
    letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
    prime_largest_bucket_ge_ceiling factor.val (coefficient : ZMod factor.val) times
  rw [minimum] at local_bound
  exact local_bound.trans (prime_factor_bucket_le_largest coefficient times factor)

/-- Every schedule obeys the manuscript's optimum separation upper bound. -/
theorem schedule_distance_optimal_bound {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ)
    (admitted : 2 ≤ modulus) :
    scheduleStateDistance modulus coefficient times ≤
      Fintype.card Index - (Fintype.card Index ⌈/⌉ leastPrimeSamplingRank modulus coefficient) := by
  rw [schedule_state_distance_formula modulus coefficient times admitted]
  exact Nat.sub_le_sub_left
    (global_bucket_ge_least_ceiling modulus coefficient times admitted) _

/-- No prime class in a consecutive block exceeds the least-rank ceiling. -/
theorem consecutive_global_bucket_le_least_ceiling
    (modulus coefficient start count : ℕ) (admitted : 2 ≤ modulus) :
    largestPrimeAcquisitionBucket modulus coefficient (consecutiveTimes start count) ≤
      count ⌈/⌉ leastPrimeSamplingRank modulus coefficient := by
  apply Finset.sup_le
  intro factor _
  have rank_least := least_prime_sampling_rank_le modulus coefficient factor
  have least_positive : 0 < leastPrimeSamplingRank modulus coefficient :=
    lt_of_lt_of_le (by decide : 0 < 2)
      (least_prime_sampling_rank_two_le modulus coefficient admitted)
  have rank_positive : 0 < primeFieldRank coefficient factor :=
    least_positive.trans_le rank_least
  have covers : count ≤ leastPrimeSamplingRank modulus coefficient *
      (count ⌈/⌉ leastPrimeSamplingRank modulus coefficient) :=
    (ceilDiv_le_iff_le_mul least_positive).mp le_rfl
  have monotone : count ⌈/⌉ primeFieldRank coefficient factor ≤
      count ⌈/⌉ leastPrimeSamplingRank modulus coefficient :=
    (ceilDiv_le_iff_le_mul rank_positive).mpr
      (covers.trans (Nat.mul_le_mul_right _ rank_least))
  have class_bound : primeFactorBucket coefficient (consecutiveTimes start count) factor ≤
      count ⌈/⌉ primeFieldRank coefficient factor :=
    letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
    consecutive_largest_bucket_le_ceiling factor.val (coefficient : ZMod factor.val) start count
  exact class_bound.trans monotone

/-- Consecutive indices attain the largest possible worst-case separation. -/
theorem consecutive_schedule_optimal
    (modulus coefficient start count : ℕ) [NeZero modulus] (count_positive : 0 < count)
    (admitted : 2 ≤ modulus) :
    scheduleStateDistance modulus coefficient (consecutiveTimes start count) =
      count - (count ⌈/⌉ leastPrimeSamplingRank modulus coefficient) := by
  let : Nonempty (Fin count) := Fin.pos_iff_nonempty.mp count_positive
  rw [schedule_state_distance_formula modulus coefficient (consecutiveTimes start count) admitted]
  simp only [Fintype.card_fin]
  have lower := global_bucket_ge_least_ceiling modulus coefficient
    (consecutiveTimes start count) admitted
  simp only [Fintype.card_fin] at lower
  have upper := consecutive_global_bucket_le_least_ceiling modulus coefficient start count admitted
  have equal : largestPrimeAcquisitionBucket modulus coefficient (consecutiveTimes start count) =
      count ⌈/⌉ leastPrimeSamplingRank modulus coefficient := by omega
  rw [equal]

end Continuance.ScheduledRecovery
