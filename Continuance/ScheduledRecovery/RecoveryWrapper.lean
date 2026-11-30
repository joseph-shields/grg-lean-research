import Continuance.ScheduledRecovery.BezoutLoop
import Continuance.ScheduledRecovery.FastDoubling

/-!
# The validated exact-recovery wrapper

The source `recover_exact` obtains Bézout coefficients for the modulus and
the modular lag weights. This file connects that concrete list to the
finite-index inverse contract already proved for scheduled records.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

private theorem weighted_sum_eq_indexed (coefficients : List ℤ) (values : List ℕ)
    (lengths : coefficients.length = values.length) :
    weightedSum coefficients values =
      ∑ index : Fin values.length,
        coefficients.get (Fin.cast lengths.symm index) * (values.get index : ℤ) := by
  rw [weightedSum, ← Fin.sum_univ_fun_getElem]
  have zipLength : (coefficients.zip values).length = values.length := by
    simp [lengths]
  rw [← (Finset.sum_equiv (Fin.castOrderIso zipLength).toEquiv)]
  · intro index
    simp
  · intro index _
    simp

/-- The exact list emitted by the source-shaped Bézout loop supplies the
indexed relation used by the mathematical inverse. -/
theorem source_bezout_indexed (first : ℕ) (rest : List ℕ) :
    ∃ (firstCoefficient : ℤ) (tail : List ℤ)
      (lengths : tail.length = rest.length),
      (sourceBezoutNonempty first rest).2 = firstCoefficient :: tail ∧
      ((sourceBezoutNonempty first rest).1 : ℤ) =
        firstCoefficient * first +
          ∑ index : Fin rest.length,
            tail.get (Fin.cast lengths.symm index) * (rest.get index : ℤ) := by
  obtain ⟨length, combination, _⟩ := source_bezout_nonempty_correct first rest
  cases coefficientList : (sourceBezoutNonempty first rest).2 with
  | nil =>
      simp [coefficientList] at length
  | cons firstCoefficient tail =>
      have tailLength : tail.length = rest.length := by
        simpa [coefficientList] using length
      refine ⟨firstCoefficient, tail, tailLength, rfl, ?_⟩
      · rw [coefficientList] at combination
        simp only [weightedSum, List.zip_cons_cons, List.map_cons, List.sum_cons] at combination
        have indexed := weighted_sum_eq_indexed tail rest tailLength
        simpa [weightedSum] using combination.symm.trans
          (congrArg (fun other : ℤ => firstCoefficient * first + other) indexed)

/-- The actual source passes modular fast-doubling weights into Bézout. -/
def modularLagWeights (modulus coefficient : ℕ) (lags : List ℕ) : List ℕ :=
  (lagWeights coefficient lags).map (· % modulus)

private theorem modular_lag_weight_get {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (lags : List ℕ)
    (index : Fin (modularLagWeights modulus coefficient lags).length) :
    ((modularLagWeights modulus coefficient lags).get index : ZMod modulus) =
      ((recurrenceCoefficient coefficient
        (lags.get (Fin.cast (by simp [modularLagWeights, lagWeights]) index)) : ℕ) :
        ZMod modulus) := by
  have bound : index.val < lags.length := by
    simpa [modularLagWeights, lagWeights] using index.isLt
  have image : (modularLagWeights modulus coefficient lags).get index =
      recurrenceCoefficient coefficient (lags.get ⟨index.val, bound⟩) % modulus := by
    have mapBound : index.val <
        (lags.map (fun time => recurrenceCoefficient coefficient time % modulus)).length := by
      simpa using bound
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp [modularLagWeights, lagWeights, List.map_map]
  rw [image, ZMod.natCast_mod]
  congr 1

/-- Each reduced multiplier supplied to the Bézout call is the first
coordinate computed by the checked source-shaped fast-doubling loop. -/
theorem modular_lag_weight_fast_pair {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (lags : List ℕ)
    (index : Fin (modularLagWeights modulus coefficient lags).length) :
    ((modularLagWeights modulus coefficient lags).get index : ZMod modulus) =
      (fastPairBits (coefficient : ZMod modulus)
        (sourceBinaryBits
          (lags.get (Fin.cast (by simp [modularLagWeights, lagWeights]) index)))).1 := by
  rw [modular_lag_weight_get, fast_pair_source_bits_correct]
  exact coefficient_map (Nat.castRingHom (ZMod modulus)) coefficient _

private theorem gcd_mod_of_dvd (modulus weight divisor : ℕ)
    (divides : divisor ∣ modulus) :
    Nat.gcd (weight % modulus) divisor = Nat.gcd weight divisor := by
  have right : Nat.gcd modulus divisor = divisor :=
    Nat.gcd_eq_right_iff_dvd.mpr divides
  calc
    Nat.gcd (weight % modulus) divisor =
        Nat.gcd (weight % modulus) (Nat.gcd modulus divisor) := by rw [right]
    _ = Nat.gcd (Nat.gcd (weight % modulus) modulus) divisor := by
      rw [Nat.gcd_assoc]
    _ = Nat.gcd (Nat.gcd modulus weight) divisor := by
      exact congrArg (fun n => Nat.gcd n divisor) (Nat.gcd_rec modulus weight).symm
    _ = Nat.gcd weight (Nat.gcd modulus divisor) := by
      rw [Nat.gcd_comm modulus weight, Nat.gcd_assoc]
    _ = Nat.gcd weight divisor := by rw [right]

/-- Reducing each lag multiplier modulo the modulus preserves the exact
schedule ambiguity gcd, including composite moduli. -/
theorem modular_lag_weights_common_divisor (modulus coefficient : ℕ)
    (lags : List ℕ) :
    commonDivisor modulus (modularLagWeights modulus coefficient lags) =
      commonDivisor modulus (lagWeights coefficient lags) := by
  have all : ∀ values : List ℕ,
      commonDivisor modulus (values.map (· % modulus)) =
        commonDivisor modulus values := by
    intro values
    induction values with
    | nil => rfl
    | cons weight tail induction_hypothesis =>
        simp only [List.map_cons, commonDivisor]
        rw [induction_hypothesis]
        exact gcd_mod_of_dvd modulus weight (commonDivisor modulus tail)
          (common_divisor_dvd_modulus modulus tail)
  exact all (lagWeights coefficient lags)

/-- The reconstruction needs only the modular coefficient identity. This
form accepts the exact reduced multipliers passed by the Python wrapper. -/
theorem recover_lag_from_residue_combination {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (lags : List ℕ)
    (coefficients : Fin lags.length → ℤ)
    (combination : ∑ index : Fin lags.length,
      (coefficients index : ZMod modulus) *
        ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus) = 1)
    (state : ZMod modulus × ZMod modulus) :
    recoverLag coefficient lags coefficients (lagRecord coefficient lags state) = state := by
  apply Prod.ext
  · rfl
  · change (∑ index, (coefficients index : ZMod modulus) *
        ((lagRecord coefficient lags state).2 index -
          (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * state.1)) =
      state.2
    calc
      _ = ∑ index, ((coefficients index : ZMod modulus) *
          ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus)) * state.2 := by
        apply Finset.sum_congr rfl
        intro index _
        dsimp [lagRecord]
        ring
      _ = (∑ index, (coefficients index : ZMod modulus) *
          ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus)) * state.2 :=
        (Finset.sum_mul _ _ _).symm
      _ = state.2 := by rw [combination, one_mul]

/-- When the concrete Bézout loop returns one, its emitted tail coefficients
form a unit combination after casting to the modular ring. -/
theorem source_bezout_unit_modular {modulus : ℕ} [NeZero modulus]
    (values : List ℕ)
    (unit : (sourceBezoutNonempty modulus values).1 = 1) :
    ∃ (firstCoefficient : ℤ) (tail : List ℤ)
      (lengths : tail.length = values.length),
      (sourceBezoutNonempty modulus values).2 = firstCoefficient :: tail ∧
      ∑ index : Fin values.length,
        (tail.get (Fin.cast lengths.symm index) : ZMod modulus) *
          (values.get index : ZMod modulus) = 1 := by
  obtain ⟨firstCoefficient, tail, lengths, output, relation⟩ :=
    source_bezout_indexed modulus values
  refine ⟨firstCoefficient, tail, lengths, output, ?_⟩
  rw [unit] at relation
  have casted := congrArg (fun value : ℤ => (value : ZMod modulus)) relation
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, Int.cast_one, ZMod.natCast_self, mul_zero, zero_add,
    Nat.cast_one] using casted.symm

/-- The concrete list returned for `[q] + modular multipliers` yields
coefficients for every lag in the existing scheduled inverse. -/
theorem source_modular_lag_combination {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1) :
    ∃ (firstCoefficient : ℤ) (tail : List ℤ)
      (lengths : tail.length = lags.length),
      (sourceBezoutNonempty modulus
        (modularLagWeights modulus coefficient lags)).2 = firstCoefficient :: tail ∧
      ∑ index : Fin lags.length,
        ((tail.get (Fin.cast lengths.symm index) : ℤ) : ZMod modulus) *
          ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus) = 1 := by
  let weights := modularLagWeights modulus coefficient lags
  have weightsLength : weights.length = lags.length := by
    simp [weights, modularLagWeights, lagWeights]
  have unit : (sourceBezoutNonempty modulus weights).1 = 1 := by
    rw [source_bezout_gcd_eq_common_divisor]
    simpa [weights] using
      (modular_lag_weights_common_divisor modulus coefficient lags).trans recoverable
  obtain ⟨firstCoefficient, tail, tailLength, output, combination⟩ :=
    source_bezout_unit_modular weights unit
  have lengths : tail.length = lags.length := tailLength.trans weightsLength
  refine ⟨firstCoefficient, tail, lengths, output, ?_⟩
  calc
    _ = ∑ index : Fin weights.length,
        (tail.get (Fin.cast tailLength.symm index) : ZMod modulus) *
          (weights.get index : ZMod modulus) := by
      symm
      apply Finset.sum_equiv (Fin.castOrderIso weightsLength).toEquiv
      · intro index
        simp
      · intro index _
        have coefficientIndex :
            Fin.cast tailLength.symm index =
              Fin.cast lengths.symm ((Fin.castOrderIso weightsLength).toEquiv index) := by
          apply Fin.ext
          rfl
        rw [coefficientIndex]
        congr 1
        simpa [weights, Fin.castOrderIso] using
          (modular_lag_weight_get (modulus := modulus) coefficient lags index)
    _ = 1 := combination

/-- On every attained record of a gcd-one schedule, the literal Bézout
coefficient list computed from reduced multipliers reconstructs the initial
state and the source's closed backward formula is the final step. -/
theorem source_bezout_recovers_schedule {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1) :
    ∃ (firstCoefficient : ℤ) (tail : List ℤ)
      (lengths : tail.length = lags.length),
      (sourceBezoutNonempty modulus
        (modularLagWeights modulus coefficient lags)).2 = firstCoefficient :: tail ∧
      ∀ state : ZMod modulus × ZMod modulus,
        recoverSchedule coefficient firstTime lags
          (fun index => tail.get (Fin.cast lengths.symm index))
          (scheduleRecord coefficient firstTime lags state) = state := by
  obtain ⟨firstCoefficient, tail, lengths, output, combination⟩ :=
    source_modular_lag_combination coefficient lags recoverable
  refine ⟨firstCoefficient, tail, lengths, output, ?_⟩
  intro state
  change (shiftEquiv (coefficient : ZMod modulus) firstTime).symm
    (recoverLag coefficient lags
      (fun index => tail.get (Fin.cast lengths.symm index))
      (lagRecord coefficient lags
        (shiftEquiv (coefficient : ZMod modulus) firstTime state))) = state
  rw [recover_lag_from_residue_combination coefficient lags
    (fun index => tail.get (Fin.cast lengths.symm index)) combination,
    AddEquiv.symm_apply_apply]

/-- With the actual source Bézout coefficients, full replay succeeds exactly
for records in the scheduled map's image. This is the mathematical success or
inconsistency split after validation and the gcd-one branch. -/
theorem source_bezout_replay_iff_attained {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1) :
    ∃ (firstCoefficient : ℤ) (tail : List ℤ)
      (lengths : tail.length = lags.length),
      (sourceBezoutNonempty modulus
        (modularLagWeights modulus coefficient lags)).2 = firstCoefficient :: tail ∧
      ∀ record : ZMod modulus × (Fin lags.length → ZMod modulus),
        scheduleRecord coefficient firstTime lags
          (recoverSchedule coefficient firstTime lags
            (fun index => tail.get (Fin.cast lengths.symm index)) record) = record ↔
          ∃ state : ZMod modulus × ZMod modulus,
            scheduleRecord coefficient firstTime lags state = record := by
  obtain ⟨firstCoefficient, tail, lengths, output, recovered⟩ :=
    source_bezout_recovers_schedule coefficient firstTime lags recoverable
  refine ⟨firstCoefficient, tail, lengths, output, ?_⟩
  intro record
  constructor
  · intro equal
    exact ⟨recoverSchedule coefficient firstTime lags
      (fun index => tail.get (Fin.cast lengths.symm index)) record, equal⟩
  · rintro ⟨state, rfl⟩
    rw [recovered state]

end Continuance.ScheduledRecovery
