import Continuance.ScheduledRecovery.RecoveryWrapper
import Mathlib.Data.List.GetD

/-!
# Three outcomes of exact scheduled recovery

This pure Lean program takes a validated scheduled record. It uses the
source-shaped Bézout output list, rejects nonunit gcds first, constructs one
candidate, and replays all readings before returning that candidate. It does
not parse Python objects or model Python exception messages.
-/

namespace Continuance.ScheduledRecovery

/-- Take the actual coefficient tail emitted by the source-shaped loop.
`getD` makes the operation total; the earlier length theorem proves the
default cannot be reached for a valid lag index. -/
def sourceTailCoefficients (modulus coefficient : ℕ) (lags : List ℕ) :
    Fin lags.length → ℤ :=
  fun index => ((sourceBezoutNonempty modulus
    (modularLagWeights modulus coefficient lags)).2.drop 1).getD index.val 0

/-- The total `getD` view reads precisely the coefficient tail in the
source list; no default coefficient is used. -/
theorem source_tail_coefficients_of_output (modulus coefficient : ℕ)
    (lags : List ℕ) (firstCoefficient : ℤ) (tail : List ℤ)
    (lengths : tail.length = lags.length)
    (output : (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).2 = firstCoefficient :: tail) :
    sourceTailCoefficients modulus coefficient lags =
      fun index => tail.get (Fin.cast lengths.symm index) := by
  funext index
  have indexBound : index.val < tail.length := by simp [lengths, index.isLt]
  simp only [sourceTailCoefficients, output, List.drop_one, List.tail_cons]
  rw [List.getD_eq_getElem tail 0 indexBound]
  rfl

/-- Explicit source-style outcomes after times, values and parameters have
already passed validation. -/
inductive ExactRecoveryOutcome (State : Type*) where
  | recovered : State → ExactRecoveryOutcome State
  | ambiguous : ExactRecoveryOutcome State
  | inconsistent : ExactRecoveryOutcome State
deriving DecidableEq

/-- The source's mathematical gcd, candidate and full-replay branch order,
for a complete scheduled record. -/
def sourceScheduledOutcome {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus)) :
    ExactRecoveryOutcome (ZMod modulus × ZMod modulus) :=
  if (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).1 = 1 then
    let candidate := recoverSchedule coefficient firstTime lags
      (sourceTailCoefficients modulus coefficient lags) record
    if scheduleRecord coefficient firstTime lags candidate = record then
      .recovered candidate
    else
      .inconsistent
  else
    .ambiguous

/-- The source-shaped loop's branch variable equals the mathematical
scheduled-fibre gcd, even though its inputs were reduced modulo `q`. -/
theorem source_scheduled_gcd_eq {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (lags : List ℕ) :
    (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).1 =
        commonDivisor modulus (lagWeights coefficient lags) := by
  rw [source_bezout_gcd_eq_common_divisor,
    modular_lag_weights_common_divisor]

/-- The nonunit branch reports ambiguity before inspecting consistency. -/
theorem source_scheduled_outcome_ambiguous {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus))
    (ambiguous : commonDivisor modulus (lagWeights coefficient lags) ≠ 1) :
    sourceScheduledOutcome coefficient firstTime lags record =
      ExactRecoveryOutcome.ambiguous := by
  simp [sourceScheduledOutcome, source_scheduled_gcd_eq, ambiguous]

/-- Every attained record of a recoverable schedule returns its unique
initial state, using the actual coefficient tail read by `getD`. -/
theorem source_scheduled_outcome_attained {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1)
    (state : ZMod modulus × ZMod modulus) :
    sourceScheduledOutcome coefficient firstTime lags
      (scheduleRecord coefficient firstTime lags state) =
        ExactRecoveryOutcome.recovered state := by
  obtain ⟨firstCoefficient, tail, lengths, output, recovered⟩ :=
    source_bezout_recovers_schedule coefficient firstTime lags recoverable
  have coefficientView := source_tail_coefficients_of_output modulus coefficient lags
    firstCoefficient tail lengths output
  have unit : (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).1 = 1 := by
    rw [source_scheduled_gcd_eq, recoverable]
  simp only [sourceScheduledOutcome, unit, ↓reduceIte]
  rw [coefficientView, recovered state]
  simp

/-- When the schedule is recoverable but the entire supplied record is not
attainable, the final replay reports inconsistency. -/
theorem source_scheduled_outcome_inconsistent {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus))
    (unattained : ¬ ∃ state : ZMod modulus × ZMod modulus,
      scheduleRecord coefficient firstTime lags state = record) :
    sourceScheduledOutcome coefficient firstTime lags record =
      ExactRecoveryOutcome.inconsistent := by
  have unit : (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).1 = 1 := by
    rw [source_scheduled_gcd_eq, recoverable]
  have fails (candidate : ZMod modulus × ZMod modulus) :
      scheduleRecord coefficient firstTime lags candidate ≠ record := by
    intro equality
    exact unattained ⟨candidate, equality⟩
  simp [sourceScheduledOutcome, unit, fails]

/-- Any state emitted by the source-style outcome program really reproduces
the entire supplied record, and its schedule has gcd one. -/
theorem source_scheduled_outcome_recovered_sound {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags : List ℕ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus))
    (state : ZMod modulus × ZMod modulus)
    (returned : sourceScheduledOutcome coefficient firstTime lags record =
      ExactRecoveryOutcome.recovered state) :
    commonDivisor modulus (lagWeights coefficient lags) = 1 ∧
      scheduleRecord coefficient firstTime lags state = record := by
  have unit : (sourceBezoutNonempty modulus
      (modularLagWeights modulus coefficient lags)).1 = 1 := by
    by_contra notUnit
    have ambiguous := source_scheduled_outcome_ambiguous coefficient firstTime lags
      record (by simpa [source_scheduled_gcd_eq] using notUnit)
    rw [ambiguous] at returned
    cases returned
  refine ⟨by simpa [source_scheduled_gcd_eq] using unit, ?_⟩
  simp only [sourceScheduledOutcome, unit, ↓reduceIte] at returned
  split_ifs at returned with replay
  · cases returned
    exact replay

end Continuance.ScheduledRecovery
