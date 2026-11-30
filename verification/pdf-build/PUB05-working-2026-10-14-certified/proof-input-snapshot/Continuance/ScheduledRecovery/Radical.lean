import Continuance.ScheduledRecovery.Separation
import Continuance.ScheduledRecovery.LagReduction
import Mathlib.Data.Nat.Squarefree

/-!
# Prime powers and state separation

PUB02 Corollary 4.4. The formula is invariant under replacement of a modulus
by the product of its distinct prime factors. The paper's two-sample fibre
example distinguishes this distance statement from fibre cardinality.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean Matrix

/-- The product of the distinct prime factors, as used in the manuscript. -/
def radicalModulus (modulus : ℕ) : ℕ := ∏ prime ∈ modulus.primeFactors, prime

/-- A nontrivial modulus has a nontrivial product of distinct prime factors. -/
theorem radical_modulus_admitted (modulus : ℕ) (admitted : 2 ≤ modulus) :
    2 ≤ radicalModulus modulus := by
  obtain ⟨prime, prime_is_prime, divides⟩ :=
    Nat.exists_prime_and_dvd (by omega : modulus ≠ 1)
  have member : prime ∈ modulus.primeFactors :=
    prime_is_prime.mem_primeFactors divides (by omega)
  have factor : prime ∣ radicalModulus modulus :=
    Finset.dvd_prod_of_mem id member
  exact le_trans prime_is_prime.two_le (Nat.le_of_dvd
    (Finset.prod_pos fun prime member =>
      Nat.pos_of_mem_primeFactors member) factor)

/-- The defining product has exactly the same distinct prime factors. -/
theorem radical_modulus_prime_factors (modulus : ℕ) :
    (radicalModulus modulus).primeFactors = modulus.primeFactors := by
  exact Nat.primeFactors_prod_primeFactors modulus

/-- The largest prime class depends only on the set of prime factors. -/
theorem largest_prime_bucket_of_same_factors {Index : Type*} [Fintype Index]
    (first second coefficient : ℕ) (times : Index → ℕ)
    (same : first.primeFactors = second.primeFactors) :
    largestPrimeAcquisitionBucket first coefficient times =
      largestPrimeAcquisitionBucket second coefficient times := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro factor _
    let other : SchedulePrimeFactor second := ⟨factor.val, same ▸ factor.property⟩
    have bound := prime_factor_bucket_le_largest coefficient times other
    exact bound
  · apply Finset.sup_le
    intro factor _
    let other : SchedulePrimeFactor first := ⟨factor.val, same.symm ▸ factor.property⟩
    have bound := prime_factor_bucket_le_largest coefficient times other
    exact bound

/-- Prime powers do not alter minimum separation for the fixed schedule. -/
theorem schedule_distance_radical {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ)
    (admitted : 2 ≤ modulus) :
    scheduleStateDistance modulus coefficient times =
      scheduleStateDistance (radicalModulus modulus) coefficient times := by
  have radical_admitted := radical_modulus_admitted modulus admitted
  let : NeZero (radicalModulus modulus) := ⟨by omega⟩
  rw [schedule_state_distance_formula modulus coefficient times admitted,
      schedule_state_distance_formula (radicalModulus modulus) coefficient times radical_admitted]
  congr 1
  exact largest_prime_bucket_of_same_factors modulus (radicalModulus modulus) coefficient
    times (radical_modulus_prime_factors modulus).symm

/-- The manuscript's recurrence value at the sample spacing twenty-five. -/
theorem coefficient_twenty_five : recurrenceCoefficient (1 : ℕ) 25 = 75025 := by decide

/-- Equal distance can coexist with different attained fibre cardinalities. -/
theorem modulus_five_twentyfive_fibres
    (state5 : ZMod 5 × ZMod 5) (state25 : ZMod 25 × ZMod 25) :
    Nat.card {candidate | scheduleRecord 1 0 (uniformLags 25 2) candidate =
      scheduleRecord 1 0 (uniformLags 25 2) state5} = 5 ∧
    Nat.card {candidate | scheduleRecord 1 0 (uniformLags 25 2) candidate =
      scheduleRecord 1 0 (uniformLags 25 2) state25} = 25 := by
  constructor
  · rw [uniform_schedule_fibre_card, coefficient_twenty_five]
    decide
  · rw [uniform_schedule_fibre_card, coefficient_twenty_five]
    decide

set_option maxRecDepth 4096 in
/-- Both moduli have zero separation at times 0 and 25, while their fibres differ. -/
theorem modulus_five_twentyfive_zero_distance :
    scheduleStateDistance 5 1 (![0, 25] : Fin 2 → ℕ) = 0 ∧
      scheduleStateDistance 25 1 (![0, 25] : Fin 2 → ℕ) = 0 := by
  have nonzero : (![0, 1] : Fin 2 → ZMod 5) ≠ 0 := by decide
  have output_zero :
      scheduledSamplingMatrix (1 : ZMod 5) (![0, 25] : Fin 2 → ℕ) *ᵥ ![0, 1] = 0 := by
    funext index
    fin_cases index
    · simp [scheduledSamplingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        updateMatrix]
    · change (updateMatrix (1 : ZMod 5) ^ (24 + 1)) 0 0 * 0 +
        (updateMatrix (1 : ZMod 5) ^ (24 + 1)) 0 1 * 1 = 0
      rw [update_matrix_power]
      simp
      change recurrenceCoefficient ((1 : ℕ) : ZMod 5) 25 = 0
      rw [← coefficient_natCast (R := ZMod 5) 1 25, coefficient_twenty_five]
      decide
  have zero_output : supportWeight
      (scheduledSamplingMatrix (1 : ZMod 5) (![0, 25] : Fin 2 → ℕ) *ᵥ ![0, 1]) = 0 := by
    rw [output_zero]
    simp [supportWeight, outputSupport]
  have first : scheduleStateDistance 5 1 (![0, 25] : Fin 2 → ℕ) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    change 0 ∈ recordSeparationWeights
      (scheduledSamplingMatrix (1 : ZMod 5) (![0, 25] : Fin 2 → ℕ))
    rw [record_separation_weights_eq]
    exact ⟨![0, 1], nonzero, zero_output⟩
  constructor
  · exact first
  · have radical_value : radicalModulus 25 = 5 := by
      rw [show (25 : ℕ) = 5 ^ 2 by norm_num, radicalModulus,
        Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) (by decide : Nat.Prime 5)]
      simp
    rw [schedule_distance_radical 25 1 (![0, 25] : Fin 2 → ℕ) (by decide), radical_value]
    exact first

end Continuance.ScheduledRecovery
