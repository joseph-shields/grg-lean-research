import Continuance.ScheduledRecovery.Identities
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Prime-field sampling directions

PUB02 Lemma 4.1. A direction is an actual projective class of a nonzero
sampling row. The update is induced by an invertible linear map; its
finite projective orbit gives the exact first-return rank and zero indices.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

variable {K : Type*} [Field K]

/-- The recurrence update, as an invertible linear map on the row coordinates. -/
def rowUpdate (coefficient : K) : (K × K) ≃ₗ[K] (K × K) where
  toFun := advance coefficient
  invFun := reverse coefficient
  left_inv := reverse_after_continue coefficient
  right_inv := continue_after_reverse coefficient
  map_add' left right := by
    apply Prod.ext
    · rfl
    · dsimp [advance]
      ring
  map_smul' scalar state := by
    apply Prod.ext
    · rfl
    · dsimp [advance]
      ring

/-- The actual first-coordinate sensor row after the specified number of updates. -/
def samplingRow (coefficient : K) (time : ℕ) : K × K :=
  (advance coefficient)^[time] (1, 0)

/-- Zero remains zero under every iterate of the linear update. -/
theorem row_update_iterate_zero (coefficient : K) (time : ℕ) :
    (advance coefficient)^[time] 0 = 0 := by
  induction time with
  | zero => rfl
  | succ time induction_hypothesis =>
      rw [Function.iterate_succ_apply', induction_hypothesis]
      simp [advance]

/-- Every sampling row is nonzero because the update is invertible. -/
theorem sampling_row_nonzero (coefficient : K) (time : ℕ) :
    samplingRow coefficient time ≠ 0 := by
  intro zero_row
  have injective : Function.Injective (advance coefficient) := (rowUpdate coefficient).injective
  have initial_zero := injective.iterate time (zero_row.trans (row_update_iterate_zero coefficient time).symm)
  have first_zero : (1 : K) = 0 := congrArg Prod.fst initial_zero
  exact one_ne_zero first_zero

/-- These pair coordinates are the first row of the actual matrix power. -/
theorem sampling_row_matrix_power (coefficient : K) (time : ℕ) :
    samplingRow coefficient time =
      ((updateMatrix coefficient ^ time) 0 0, (updateMatrix coefficient ^ time) 0 1) := by
  cases time with
  | zero => simp [samplingRow]
  | succ time => simp [samplingRow, repeated_continuation, update_matrix_power]

/-- The second coordinate of the sampling row is exactly the recurrence coefficient. -/
theorem sampling_row_second (coefficient : K) (time : ℕ) :
    (samplingRow coefficient time).2 = recurrenceCoefficient coefficient time := by
  cases time with
  | zero => rfl
  | succ time => simp [samplingRow, repeated_continuation]

/-- The projective direction of the actual, nonzero sampling row. -/
def samplingDirection (coefficient : K) (time : ℕ) : Projectivization K (K × K) :=
  Projectivization.mk K (samplingRow coefficient time) (sampling_row_nonzero coefficient time)

/-- The projective action induced by the same invertible recurrence. -/
def directionUpdate (coefficient : K) : Projectivization K (K × K) → Projectivization K (K × K) :=
  Projectivization.map (rowUpdate coefficient).toLinearMap (rowUpdate coefficient).injective

/-- The induced direction update is injective. -/
theorem direction_update_injective (coefficient : K) : Function.Injective (directionUpdate coefficient) :=
  Projectivization.map_injective _ _

/-- Updating the direction once gives the next actual sampling direction. -/
theorem sampling_direction_next (coefficient : K) (time : ℕ) :
    directionUpdate coefficient (samplingDirection coefficient time) =
      samplingDirection coefficient (time + 1) := by
  dsimp [directionUpdate, samplingDirection]
  rw [Projectivization.map_mk]
  congr 1
  exact (Function.iterate_succ_apply' (advance coefficient) time (1, 0)).symm

/-- Every sampling direction is in the projective orbit of the initial sensor. -/
theorem sampling_direction_iterate (coefficient : K) (time : ℕ) :
    (directionUpdate coefficient)^[time] (samplingDirection coefficient 0) =
      samplingDirection coefficient time := by
  induction time with
  | zero => rfl
  | succ time induction_hypothesis =>
      rw [Function.iterate_succ_apply', induction_hypothesis, sampling_direction_next]

/-- A return to the initial projective direction is exactly a zero recurrence term. -/
theorem sampling_direction_return_iff (coefficient : K) (time : ℕ) :
    samplingDirection coefficient time = samplingDirection coefficient 0 ↔
      recurrenceCoefficient coefficient time = 0 := by
  rw [samplingDirection, samplingDirection, Projectivization.mk_eq_mk_iff']
  change (∃ scalar : K, scalar • (1, 0) = samplingRow coefficient time) ↔ _
  rw [← sampling_row_second coefficient time]
  constructor
  · rintro ⟨scalar, same⟩
    have second := congrArg Prod.snd same
    simpa using second.symm
  · intro second_zero
    refine ⟨(samplingRow coefficient time).1, ?_⟩
    apply Prod.ext <;> simp [second_zero]

/-- The least positive projective return, not the full-state period. -/
noncomputable def samplingRank (coefficient : K) : ℕ :=
  Function.minimalPeriod (directionUpdate coefficient) (samplingDirection coefficient 0)

/-- There are exactly |K|+1 row directions over a finite field. -/
theorem sampling_direction_card [Finite K] :
    Nat.card (Projectivization K (K × K)) = Nat.card K + 1 := by
  apply Projectivization.card_of_finrank_two
  simp [Module.finrank_prod]

/-- Finite invertible direction dynamics make the rank positive. -/
theorem sampling_rank_positive [Finite K] (coefficient : K) : 0 < samplingRank coefficient :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((direction_update_injective coefficient).mem_periodicPts _)

/-- The first return cannot exceed the number of projective directions. -/
theorem sampling_rank_upper_bound [Finite K] (coefficient : K) :
    samplingRank coefficient ≤ Nat.card K + 1 := by
  let := Fintype.ofFinite (Projectivization K (K × K))
  have upper := Function.minimalPeriod_le_card (f := directionUpdate coefficient)
    (x := samplingDirection coefficient 0)
  change samplingRank coefficient ≤ Fintype.card (Projectivization K (K × K)) at upper
  rw [Fintype.card_eq_nat_card, sampling_direction_card] at upper
  exact upper

/-- Every zero recurrence index is precisely a multiple of the projective rank. -/
theorem coefficient_zero_iff_rank_dvd (coefficient : K) (time : ℕ) :
    recurrenceCoefficient coefficient time = 0 ↔ samplingRank coefficient ∣ time := by
  rw [← sampling_direction_return_iff, ← sampling_direction_iterate]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- Time one does not return, so the positive rank is at least two. -/
theorem sampling_rank_lower_bound [Finite K] (coefficient : K) : 2 ≤ samplingRank coefficient := by
  have positive := sampling_rank_positive coefficient
  have not_one : samplingRank coefficient ≠ 1 := by
    intro one
    have zero_coefficient := (coefficient_zero_iff_rank_dvd coefficient 1).mpr (by rw [one])
    exact one_ne_zero zero_coefficient
  omega

/-- Two directions agree exactly when their indices have the same rank residue. -/
theorem sampling_direction_eq_iff_mod [Finite K] (coefficient : K) (first second : ℕ) :
    samplingDirection coefficient first = samplingDirection coefficient second ↔
      first % samplingRank coefficient = second % samplingRank coefficient := by
  have positive := sampling_rank_positive coefficient
  rw [← sampling_direction_iterate coefficient first, ← sampling_direction_iterate coefficient second]
  have first_mod := Function.iterate_mod_minimalPeriod_eq
    (f := directionUpdate coefficient) (x := samplingDirection coefficient 0) (n := first)
  have second_mod := Function.iterate_mod_minimalPeriod_eq
    (f := directionUpdate coefficient) (x := samplingDirection coefficient 0) (n := second)
  rw [← first_mod, ← second_mod]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Nat.mod_lt _ positive) (Nat.mod_lt _ positive)

/-- The manuscript's proportional-row criterion, with the actual matrix row coordinates. -/
theorem sampling_rows_proportional_iff_mod [Finite K]
    (coefficient : K) (first second : ℕ) :
    (∃ scalar : K, scalar • samplingRow coefficient second = samplingRow coefficient first) ↔
      first % samplingRank coefficient = second % samplingRank coefficient := by
  rw [← Projectivization.mk_eq_mk_iff' K _ _
    (sampling_row_nonzero coefficient first) (sampling_row_nonzero coefficient second)]
  exact sampling_direction_eq_iff_mod coefficient first second

/-- The exact rank bound for every prime dividing the manuscript's modulus. -/
theorem prime_sampling_rank_bounds (prime : ℕ) [Fact prime.Prime] (coefficient : ZMod prime) :
    2 ≤ samplingRank coefficient ∧ samplingRank coefficient ≤ prime + 1 := by
  exact ⟨sampling_rank_lower_bound coefficient, by simpa [Nat.card_eq_fintype_card] using sampling_rank_upper_bound coefficient⟩


/-- The projective period is exactly the manuscript's least positive zero index. -/
theorem sampling_rank_first_zero [Finite K] (coefficient : K) :
    recurrenceCoefficient coefficient (samplingRank coefficient) = 0 ∧
      ∀ time : ℕ, 0 < time → recurrenceCoefficient coefficient time = 0 →
        samplingRank coefficient ≤ time := by
  constructor
  · exact (coefficient_zero_iff_rank_dvd coefficient _).mpr (dvd_refl _)
  · intro time positive zero_coefficient
    exact Nat.le_of_dvd positive ((coefficient_zero_iff_rank_dvd coefficient time).mp zero_coefficient)

/-- An explicit first-zero certificate identifies the rank, without enumerating its dynamics. -/
theorem sampling_rank_eq_of_first_zero [Finite K] (coefficient : K) (time : ℕ)
    (positive : 0 < time) (zero_coefficient : recurrenceCoefficient coefficient time = 0)
    (earlier : ∀ index : ℕ, 0 < index → index < time → recurrenceCoefficient coefficient index ≠ 0) :
    samplingRank coefficient = time := by
  have upper := (sampling_rank_first_zero coefficient).2 time positive zero_coefficient
  by_contra different
  have smaller : samplingRank coefficient < time := lt_of_le_of_ne upper different
  exact earlier _ (sampling_rank_positive coefficient) smaller (sampling_rank_first_zero coefficient).1

/-- At the first projective return, the actual matrix power is a scalar identity. -/
theorem update_matrix_at_sampling_rank [Finite K] (coefficient : K) :
    updateMatrix coefficient ^ samplingRank coefficient =
      recurrenceCoefficient coefficient (samplingRank coefficient - 1) •
        (1 : Matrix (Fin 2) (Fin 2) K) := by
  have lower := sampling_rank_lower_bound coefficient
  have zero_coefficient := (sampling_rank_first_zero coefficient).1
  have index : samplingRank coefficient = (samplingRank coefficient - 1) + 1 := by omega
  have after : recurrenceCoefficient coefficient ((samplingRank coefficient - 1) + 2) =
      recurrenceCoefficient coefficient (samplingRank coefficient - 1) := by
    rw [coefficient_step, ← index, zero_coefficient]
    simp
  conv_lhs => rw [index, update_matrix_power]
  rw [← index, zero_coefficient, after]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The return scalar is nonzero, so the scalar matrix really preserves directions. -/
theorem sampling_rank_return_scalar_nonzero [Finite K] (coefficient : K) :
    recurrenceCoefficient coefficient (samplingRank coefficient - 1) ≠ 0 := by
  have lower := sampling_rank_lower_bound coefficient
  have positive : 0 < samplingRank coefficient - 1 := by omega
  have before : samplingRank coefficient - 1 < samplingRank coefficient := by omega
  intro scalar_zero
  have too_early := (sampling_rank_first_zero coefficient).2 _ positive scalar_zero
  omega

/-- Proportionality can equivalently require an explicitly nonzero field scalar. -/
theorem sampling_rows_nonzero_proportional_iff_mod [Finite K]
    (coefficient : K) (first second : ℕ) :
    (∃ scalar : K, scalar ≠ 0 ∧ scalar • samplingRow coefficient second = samplingRow coefficient first) ↔
      first % samplingRank coefficient = second % samplingRank coefficient := by
  constructor
  · rintro ⟨scalar, _, same⟩
    exact (sampling_rows_proportional_iff_mod coefficient first second).mp ⟨scalar, same⟩
  · intro same_residue
    obtain ⟨scalar, same⟩ := (sampling_rows_proportional_iff_mod coefficient first second).mpr same_residue
    refine ⟨scalar, ?_, same⟩
    intro scalar_zero
    apply sampling_row_nonzero coefficient first
    rw [← same, scalar_zero, zero_smul]

/-- A checked first-zero certificate gives the four-direction orbit modulo three. -/
theorem modulo3_sampling_rank : samplingRank (1 : ZMod 3) = 4 := by
  apply sampling_rank_eq_of_first_zero _ 4 (by decide) (by decide)
  have finite_certificate : ∀ index : Fin 4, index.val ≠ 0 →
      recurrenceCoefficient (1 : ZMod 3) index.val ≠ 0 := by decide
  intro index positive earlier
  exact finite_certificate ⟨index, earlier⟩ (Nat.ne_of_gt positive)

/-- Projective return need not mean that the entire state has returned. -/
theorem modulo3_projective_return_not_state_return :
    updateMatrix (1 : ZMod 3) ^ 4 = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
      updateMatrix (1 : ZMod 3) ^ 4 ≠ 1 ∧ updateMatrix (1 : ZMod 3) ^ 8 = 1 := by decide

end Continuance.ScheduledRecovery
