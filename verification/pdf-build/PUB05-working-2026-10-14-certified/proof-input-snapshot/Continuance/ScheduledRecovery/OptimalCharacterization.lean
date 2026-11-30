import Continuance.ScheduledRecovery.Optimal

/-!
# Characterization of all optimal schedules

PUB02 Corollary 5.2. Theorem 5.1 supplies the unavoidable lower bound on
the largest acquisition class; here every class is bounded from above.
-/

namespace Continuance.ScheduledRecovery

/-- Actual number of acquisitions in one prime-factor rank-residue class. -/
noncomputable def primeClassCount {Index : Type*} [Fintype Index] {modulus : ℕ}
    (coefficient : ℕ) (times : Index → ℕ) (factor : SchedulePrimeFactor modulus)
    (residue : Fin (primeFieldRank coefficient factor)) : ℕ :=
  letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  acquisitionBucket (coefficient : ZMod factor.val) times residue.val

/-- Bounding every class is equivalent to bounding the largest prime class. -/
theorem all_prime_classes_le_iff_global_le {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) (ceiling : ℕ) :
    (∀ factor : SchedulePrimeFactor modulus,
      ∀ residue : Fin (primeFieldRank coefficient factor),
        primeClassCount coefficient times factor residue ≤ ceiling) ↔
      largestPrimeAcquisitionBucket modulus coefficient times ≤ ceiling := by
  constructor
  · intro all_classes
    apply Finset.sup_le
    intro factor _
    change (Finset.univ.sup (fun residue : Fin (primeFieldRank coefficient factor) =>
      primeClassCount coefficient times factor residue)) ≤ ceiling
    apply Finset.sup_le
    intro residue _
    exact all_classes factor residue
  · intro global_bound factor residue
    have within_prime : primeClassCount coefficient times factor residue ≤
        primeFactorBucket coefficient times factor :=
      letI : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
      acquisition_bucket_le_largest (coefficient : ZMod factor.val) times residue
    exact (within_prime.trans (prime_factor_bucket_le_largest coefficient times factor)).trans
      global_bound

/-- The paper's full if-and-only-if characterization of optimal schedules. -/
theorem optimal_schedule_iff_all_prime_classes_bounded {Index : Type*}
    [Fintype Index] [Nonempty Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    scheduleStateDistance modulus coefficient times =
        Fintype.card Index -
          (Fintype.card Index ⌈/⌉ leastPrimeSamplingRank modulus coefficient) ↔
      ∀ factor : SchedulePrimeFactor modulus,
        ∀ residue : Fin (primeFieldRank coefficient factor),
          primeClassCount coefficient times factor residue ≤
            Fintype.card Index ⌈/⌉ leastPrimeSamplingRank modulus coefficient := by
  let ceiling := Fintype.card Index ⌈/⌉ leastPrimeSamplingRank modulus coefficient
  have lower := global_bucket_ge_least_ceiling modulus coefficient times admitted
  have global_le_card := largest_prime_acquisition_bucket_le_card modulus coefficient times
  have rank_two := least_prime_sampling_rank_two_le modulus coefficient admitted
  have ceiling_le_card : ceiling ≤ Fintype.card Index := by
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < leastPrimeSamplingRank modulus coefficient)).mpr
    simpa only [one_mul] using
      (Nat.mul_le_mul_right (Fintype.card Index) (by omega : 1 ≤ leastPrimeSamplingRank modulus coefficient))
  rw [all_prime_classes_le_iff_global_le]
  rw [schedule_state_distance_formula modulus coefficient times admitted]
  constructor
  · intro equality
    omega
  · intro upper
    have equal : largestPrimeAcquisitionBucket modulus coefficient times = ceiling := by omega
    rw [equal]

end Continuance.ScheduledRecovery
