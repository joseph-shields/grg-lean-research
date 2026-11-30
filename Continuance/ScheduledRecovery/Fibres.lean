import Continuance.ScheduledRecovery.Identities
import Continuance.NumberOcean.DualModular

/-!
# Scheduled fibres and recovery

Source: PUB02, Theorem 2.2. A schedule is expressed by its first sample time
and the list of lags after that time. The record retains its first reading
and one coordinate for each lag. This proof also admits repeated or zero lags;
the increasing positive-lag manuscript schedules are included.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

variable {modulus : ℕ} [NeZero modulus]

/-- The gcd of the modulus and all integer observation weights. -/
def commonDivisor (modulus : ℕ) : List ℕ → ℕ
  | [] => modulus
  | weight :: rest => Nat.gcd weight (commonDivisor modulus rest)

/-- The common divisor always divides the modulus. -/
theorem common_divisor_dvd_modulus (modulus : ℕ) (weights : List ℕ) :
    commonDivisor modulus weights ∣ modulus := by
  induction weights with
  | nil => exact dvd_refl _
  | cons weight rest induction_hypothesis =>
      exact dvd_trans (Nat.gcd_dvd_right _ _) induction_hypothesis

/-- Positive modulus gives a positive ambiguity count. -/
theorem common_divisor_positive (weights : List ℕ) :
    0 < commonDivisor modulus weights := by
  induction weights with
  | nil => exact NeZero.pos modulus
  | cons weight rest induction_hypothesis =>
      exact Nat.gcd_pos_of_pos_right weight induction_hypothesis

omit [NeZero modulus] in
/-- A multiple of an annihilating integer also annihilates the residue. -/
theorem annihilator_of_dvd (divisor value : ℕ) (divides : divisor ∣ value)
    (state : ZMod modulus) (zero : (divisor : ZMod modulus) * state = 0) :
    (value : ZMod modulus) * state = 0 := by
  obtain ⟨multiple, rfl⟩ := divides
  calc
    _ = ((divisor : ZMod modulus) * state) * (multiple : ZMod modulus) := by
      simp only [Nat.cast_mul]
      ring
    _ = 0 := by rw [zero]; simp

omit [NeZero modulus] in
/-- Two integer annihilator conditions are exactly their gcd condition. -/
theorem gcd_annihilator (first second : ℕ) (state : ZMod modulus) :
    (Nat.gcd first second : ZMod modulus) * state = 0 ↔
      (first : ZMod modulus) * state = 0 ∧ (second : ZMod modulus) * state = 0 := by
  constructor
  · intro zero
    exact ⟨annihilator_of_dvd _ _ (Nat.gcd_dvd_left _ _) state zero,
      annihilator_of_dvd _ _ (Nat.gcd_dvd_right _ _) state zero⟩
  · rintro ⟨first_zero, second_zero⟩
    have relation := congrArg (fun integer : ℤ => (integer : ZMod modulus))
      (Nat.gcd_eq_gcd_ab first second)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at relation
    rw [relation]
    calc
      _ = (Nat.gcdA first second : ZMod modulus) * ((first : ZMod modulus) * state) +
          (Nat.gcdB first second : ZMod modulus) * ((second : ZMod modulus) * state) := by ring
      _ = 0 := by rw [first_zero, second_zero]; simp

omit [NeZero modulus] in
/-- All observation weights vanish exactly when their common divisor vanishes. -/
theorem common_annihilator (weights : List ℕ) (state : ZMod modulus) :
    (commonDivisor modulus weights : ZMod modulus) * state = 0 ↔
      ∀ weight ∈ weights, (weight : ZMod modulus) * state = 0 := by
  induction weights with
  | nil => simp [commonDivisor]
  | cons weight rest induction_hypothesis =>
      simp only [commonDivisor, gcd_annihilator, induction_hypothesis, List.forall_mem_cons]

omit [NeZero modulus] in
/-- The recurrence coefficient gives the off-diagonal sampling entry at every lag. -/
theorem sampling_weight (coefficient : ZMod modulus) (lag : ℕ) :
    (updateMatrix coefficient ^ lag) 0 1 = recurrenceCoefficient coefficient lag := by
  cases lag with
  | zero => simp
  | succ lag => simp [update_matrix_power]

/-- First reading followed by each scheduled lag, all from the same state. -/
def lagRecord (coefficient : ℕ) (lags : List ℕ) :
    (ZMod modulus × ZMod modulus) →+ (ZMod modulus × (Fin lags.length → ZMod modulus)) where
  toFun state := (state.1, fun index =>
    (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * state.1 +
      (recurrenceCoefficient coefficient (lags.get index) : ℕ) * state.2)
  map_zero' := by ext <;> simp
  map_add' := by
    intro first second
    apply Prod.ext
    · rfl
    · funext index
      dsimp
      ring

omit [NeZero modulus] in
/-- The kernel is precisely a zero first coordinate and the lag congruences. -/
theorem lag_record_kernel (coefficient : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    state ∈ (lagRecord coefficient lags).ker ↔
      state.1 = 0 ∧ ∀ lag ∈ lags,
        ((recurrenceCoefficient coefficient lag : ℕ) : ZMod modulus) * state.2 = 0 := by
  change lagRecord coefficient lags state = 0 ↔ _
  constructor
  · intro equality
    have first : state.1 = 0 := congrArg Prod.fst equality
    refine ⟨first, ?_⟩
    intro lag member
    obtain ⟨index, index_eq⟩ := List.mem_iff_get.mp member
    have reading := congrFun (congrArg Prod.snd equality) index
    change (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * state.1 +
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus) * state.2 = 0 at reading
    rw [index_eq, first] at reading
    simpa using reading
  · rintro ⟨first, remaining⟩
    apply Prod.ext
    · exact first
    · funext index
      simpa [lagRecord, first] using remaining (lags.get index) (List.get_mem ..)

/-- Natural integer weights of the scheduled lag congruences. -/
def lagWeights (coefficient : ℕ) (lags : List ℕ) : List ℕ :=
  lags.map (recurrenceCoefficient coefficient)

/-- Kernel pairs correspond bijectively to one scalar annihilator. -/
def lagKernelEquiv (coefficient : ℕ) (lags : List ℕ) :
    (lagRecord coefficient lags : (ZMod modulus × ZMod modulus) →+ _).ker ≃
      (scalarReading (commonDivisor modulus (lagWeights coefficient lags) : ZMod modulus)).ker where
  toFun state := ⟨state.val.2, by
    have conditions := (lag_record_kernel coefficient lags state.val).mp state.property
    change (commonDivisor modulus (lagWeights coefficient lags) : ZMod modulus) * state.val.2 = 0
    rw [common_annihilator]
    intro weight member
    obtain ⟨lag, lag_member, rfl⟩ := List.mem_map.mp member
    exact conditions.2 lag lag_member⟩
  invFun scalar := ⟨(0, scalar.val), by
    apply (lag_record_kernel coefficient lags _).mpr
    refine ⟨rfl, ?_⟩
    have annihilates := (common_annihilator (lagWeights coefficient lags) scalar.val).mp scalar.property
    intro lag member
    exact annihilates _ (List.mem_map.mpr ⟨lag, member, rfl⟩)⟩
  left_inv state := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((lag_record_kernel coefficient lags state.val).mp state.property).1.symm
    · rfl
  right_inv _ := rfl

/-- The exact kernel size at the earliest acquisition time. -/
theorem lag_record_kernel_card (coefficient : ℕ) (lags : List ℕ) :
    Nat.card (lagRecord coefficient lags : (ZMod modulus × ZMod modulus) →+ _).ker =
      commonDivisor modulus (lagWeights coefficient lags) := by
  rw [Nat.card_congr (lagKernelEquiv coefficient lags), scalar_reading_kernel_card,
    ZMod.val_natCast, Nat.gcd_comm modulus _, ← Nat.gcd_rec]
  exact Nat.gcd_eq_right (common_divisor_dvd_modulus modulus _)

/-- Each attained earliest-time record has the exact common-divisor ambiguity. -/
theorem lag_record_fibre_card (coefficient : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | lagRecord coefficient lags candidate = lagRecord coefficient lags state} =
      commonDivisor modulus (lagWeights coefficient lags) := by
  exact (Nat.card_congr ((lagRecord coefficient lags).fiberEquivKer state)).trans
    (lag_record_kernel_card coefficient lags)

/-- One update as an additive equivalence, with the explicit reverse. -/
def updateEquiv (coefficient : ZMod modulus) :
    (ZMod modulus × ZMod modulus) ≃+ (ZMod modulus × ZMod modulus) where
  toFun := advance coefficient
  invFun := reverse coefficient
  left_inv := reverse_after_continue coefficient
  right_inv := continue_after_reverse coefficient
  map_add' first second := by
    ext <;> simp [advance, mul_add]
    all_goals ring

/-- Move the state to the first acquisition time without losing information. -/
def shiftEquiv (coefficient : ZMod modulus) : ℕ →
    ((ZMod modulus × ZMod modulus) ≃+ (ZMod modulus × ZMod modulus))
  | 0 => AddEquiv.refl _
  | time + 1 => (shiftEquiv coefficient time).trans (updateEquiv coefficient)

omit [NeZero modulus] in
/-- The time shift is exactly the repeated recurrence update. -/
theorem shift_equiv_iterate (coefficient : ZMod modulus) (time : ℕ)
    (state : ZMod modulus × ZMod modulus) :
    shiftEquiv coefficient time state = (advance coefficient)^[time] state := by
  induction time with
  | zero => rfl
  | succ time induction_hypothesis =>
      change advance coefficient (shiftEquiv coefficient time state) = _
      rw [induction_hypothesis, Function.iterate_succ_apply']

/-- Record at the first acquisition time and at each later relative lag. -/
def scheduleRecord (coefficient firstTime : ℕ) (lags : List ℕ) :
    (ZMod modulus × ZMod modulus) →+ (ZMod modulus × (Fin lags.length → ZMod modulus)) :=
  (lagRecord coefficient lags).comp (shiftEquiv (coefficient : ZMod modulus) firstTime).toAddMonoidHom

/-- Moving to the first sample preserves the record kernel by a bijection. -/
def scheduleKernelEquiv (coefficient firstTime : ℕ) (lags : List ℕ) :
    (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker ≃
      (lagRecord coefficient lags : (ZMod modulus × ZMod modulus) →+ _).ker where
  toFun state := ⟨shiftEquiv (coefficient : ZMod modulus) firstTime state.val, state.property⟩
  invFun state := ⟨(shiftEquiv (coefficient : ZMod modulus) firstTime).symm state.val, by
    change lagRecord coefficient lags
      (shiftEquiv (coefficient : ZMod modulus) firstTime
        ((shiftEquiv (coefficient : ZMod modulus) firstTime).symm state.val)) = 0
    rw [AddEquiv.apply_symm_apply]
    exact state.property⟩
  left_inv state := by apply Subtype.ext; simp
  right_inv state := by apply Subtype.ext; simp

/-- The scheduled kernel count is independent of the first acquisition time. -/
theorem schedule_record_kernel_card (coefficient firstTime : ℕ) (lags : List ℕ) :
    Nat.card (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker =
      commonDivisor modulus (lagWeights coefficient lags) := by
  rw [Nat.card_congr (scheduleKernelEquiv coefficient firstTime lags)]
  exact lag_record_kernel_card coefficient lags

/-- Every attained scheduled record has exactly the manuscript's common-divisor count. -/
theorem schedule_record_fibre_card (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | scheduleRecord coefficient firstTime lags candidate =
      scheduleRecord coefficient firstTime lags state} =
        commonDivisor modulus (lagWeights coefficient lags) := by
  exact (Nat.card_congr ((scheduleRecord coefficient firstTime lags).fiberEquivKer state)).trans
    (schedule_record_kernel_card coefficient firstTime lags)

/-- Full recovery holds exactly when the scheduled ambiguity count is one. -/
theorem schedule_record_injective_iff (coefficient firstTime : ℕ) (lags : List ℕ) :
    Function.Injective (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _) ↔
      commonDivisor modulus (lagWeights coefficient lags) = 1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← AddSubgroup.card_eq_one, schedule_record_kernel_card]

/-- The exact number of distinct attainable scheduled records. -/
theorem schedule_record_image_card (coefficient firstTime : ℕ) (lags : List ℕ) :
    Nat.card (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).range =
      modulus ^ 2 / commonDivisor modulus (lagWeights coefficient lags) := by
  have balance := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker
  have image := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange
      (scheduleRecord (modulus := modulus) coefficient firstTime lags)).toEquiv
  rw [image, schedule_record_kernel_card, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card] at balance
  rw [pow_two]
  exact (Nat.div_eq_of_eq_mul_left (common_divisor_positive _) balance).symm

omit [NeZero modulus] in
/-- Each lag coordinate is the first sensor applied after the actual number of updates. -/
theorem lag_record_actual_reading (coefficient : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) (index : Fin lags.length) :
    (lagRecord coefficient lags state).2 index =
      ((advance (coefficient : ZMod modulus))^[lags.get index] state).1 := by
  change (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * state.1 +
    ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus) * state.2 = _
  rw [coefficient_natCast]
  cases lag : lags.get index with
  | zero => simp
  | succ n => simp [update_matrix_power, repeated_continuation]

omit [NeZero modulus] in
/-- The first recorded coordinate is the sensor at the first acquisition time. -/
theorem schedule_first_reading (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    (scheduleRecord coefficient firstTime lags state).1 =
      ((advance (coefficient : ZMod modulus))^[firstTime] state).1 := by
  change (shiftEquiv (coefficient : ZMod modulus) firstTime state).1 = _
  rw [shift_equiv_iterate]

omit [NeZero modulus] in
/-- Each later coordinate uses its absolute acquisition time, lag plus first time. -/
theorem schedule_later_reading (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) (index : Fin lags.length) :
    (scheduleRecord coefficient firstTime lags state).2 index =
      ((advance (coefficient : ZMod modulus))^[lags.get index + firstTime] state).1 := by
  change (lagRecord coefficient lags
    (shiftEquiv (coefficient : ZMod modulus) firstTime state)).2 index = _
  rw [lag_record_actual_reading, shift_equiv_iterate, Function.iterate_add_apply]

omit [NeZero modulus] in
/-- Reverse the first-time shift by exactly that many predecessor updates. -/
theorem shift_equiv_reverse_iterate (coefficient : ZMod modulus) (time : ℕ)
    (state : ZMod modulus × ZMod modulus) :
    (shiftEquiv coefficient time).symm state = (reverse coefficient)^[time] state := by
  induction time generalizing state with
  | zero => rfl
  | succ time induction_hypothesis =>
      change (shiftEquiv coefficient time).symm (reverse coefficient state) = _
      rw [induction_hypothesis, Function.iterate_succ_apply]

/-- Closed reverse-time formula used by the supplied PUB02 `backward` routine.
The two coefficients are the adjacent recurrence terms at the requested time. -/
def backwardFormula {R : Type*} [CommRing R] (coefficient : R)
    (time : ℕ) (state : R × R) : R × R :=
  let a := recurrenceCoefficient coefficient time
  let b := recurrenceCoefficient coefficient (time + 1)
  (((-1 : R) ^ time) * (b * state.1 - a * state.2),
   ((-1 : R) ^ time) * (-a * state.1 + (b - coefficient * a) * state.2))

/-- The closed formula equals repeated predecessor updates for every time. -/
theorem backward_formula_eq_reverse_iterate {R : Type*} [CommRing R]
    (coefficient : R) (time : ℕ) (state : R × R) :
    backwardFormula coefficient time state = (reverse coefficient)^[time] state := by
  induction time with
  | zero => simp [backwardFormula]
  | succ time induction_hypothesis =>
      rw [Function.iterate_succ_apply', ← induction_hypothesis]
      apply Prod.ext
      · simp only [backwardFormula, reverse, pow_succ]
        rw [coefficient_step]
        ring
      · simp only [backwardFormula, reverse, pow_succ]
        rw [coefficient_step]
        ring

omit [NeZero modulus] in
/-- The same formula is the inverse of the first-time shift in the modular
record, with no separate numerical inversion assumption. -/
theorem backward_formula_eq_shift_inverse (coefficient : ZMod modulus)
    (time : ℕ) (state : ZMod modulus × ZMod modulus) :
    backwardFormula coefficient time state =
      (shiftEquiv coefficient time).symm state := by
  rw [backward_formula_eq_reverse_iterate, shift_equiv_reverse_iterate]

omit [NeZero modulus] in
/-- An integer Bezout combination of the modulus and every observation weight. -/
theorem common_divisor_bezout (weights : List ℕ) :
    ∃ (modulusCoefficient : ℤ) (coefficients : Fin weights.length → ℤ),
      (commonDivisor modulus weights : ℤ) = modulusCoefficient * modulus +
        ∑ index, coefficients index * (weights.get index : ℤ) := by
  induction weights with
  | nil => exact ⟨1, Fin.elim0, by simp [commonDivisor]⟩
  | cons weight rest induction_hypothesis =>
      obtain ⟨modulusCoefficient, coefficients, relation⟩ := induction_hypothesis
      let first := Nat.gcdA weight (commonDivisor modulus rest)
      let second := Nat.gcdB weight (commonDivisor modulus rest)
      let combined : Fin (rest.length + 1) → ℤ :=
        Fin.cons first (fun index => second * coefficients index)
      have expansion :
          (∑ index : Fin (rest.length + 1), combined index * ((weight :: rest).get index : ℤ)) =
            first * weight + second * ∑ index, coefficients index * (rest.get index : ℤ) := by
        rw [Fin.sum_univ_succ]
        simp only [combined, Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, List.get_cons_succ']
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro index _
        ring
      refine ⟨second * modulusCoefficient, combined, ?_⟩
      change (Nat.gcd weight (commonDivisor modulus rest) : ℤ) =
        second * modulusCoefficient * modulus +
          ∑ index : Fin (rest.length + 1), combined index * ((weight :: rest).get index : ℤ)
      rw [expansion, Nat.gcd_eq_gcd_ab, relation]
      dsimp [first, second]
      ring

omit [NeZero modulus] in
/-- The integer Bezout coefficients indexed by the schedule's lag positions. -/
theorem schedule_bezout (coefficient : ℕ) (lags : List ℕ) :
    ∃ (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ),
      (commonDivisor modulus (lagWeights coefficient lags) : ℤ) =
        modulusCoefficient * modulus + ∑ index, coefficients index *
          ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) := by
  obtain ⟨modulusCoefficient, coefficients, original⟩ :=
    common_divisor_bezout (modulus := modulus) (lagWeights coefficient lags)
  let indexEquiv : Fin lags.length ≃ Fin (lagWeights coefficient lags).length :=
    (Fin.castOrderIso (by simp [lagWeights])).toEquiv
  refine ⟨modulusCoefficient, fun index => coefficients (indexEquiv index), ?_⟩
  rw [original]
  congr 1
  symm
  apply Fintype.sum_equiv indexEquiv
  intro index
  simp only [lagWeights, List.get_eq_getElem, List.getElem_map]
  rfl

/-- Recover the earliest state using a supplied integer Bezout combination. -/
def recoverLag (coefficient : ℕ) (lags : List ℕ) (coefficients : Fin lags.length → ℤ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus)) : ZMod modulus × ZMod modulus :=
  (record.1, ∑ index, (coefficients index : ZMod modulus) *
    (record.2 index - (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * record.1))

omit [NeZero modulus] in
/-- Every attained earliest-time record is reconstructed by a unit Bezout combination. -/
theorem recover_lag_from_bezout (coefficient : ℕ) (lags : List ℕ)
    (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ)
    (bezout : modulusCoefficient * modulus + ∑ index, coefficients index *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1)
    (state : ZMod modulus × ZMod modulus) :
    recoverLag coefficient lags coefficients (lagRecord coefficient lags state) = state := by
  have residue_sum : ∑ index, (coefficients index : ZMod modulus) *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ZMod modulus) = 1 := by
    have casted := congrArg (fun integer : ℤ => (integer : ZMod modulus)) bezout
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
      Int.cast_one, ZMod.natCast_self, mul_zero, zero_add] using casted
  apply Prod.ext
  · rfl
  · change (∑ index, (coefficients index : ZMod modulus) *
      ((lagRecord coefficient lags state).2 index -
        (updateMatrix (coefficient : ZMod modulus) ^ lags.get index) 0 0 * state.1)) = state.2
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
      _ = state.2 := by rw [residue_sum, one_mul]

/-- Undo the first acquisition shift after the integer-combination recovery. -/
def recoverSchedule (coefficient firstTime : ℕ) (lags : List ℕ)
    (coefficients : Fin lags.length → ℤ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus)) : ZMod modulus × ZMod modulus :=
  (shiftEquiv (coefficient : ZMod modulus) firstTime).symm
    (recoverLag coefficient lags coefficients record)

omit [NeZero modulus] in
/-- The scheduled inverse's final reverse step is exactly the source's
closed `backward` formula once the first-time state has been reconstructed. -/
theorem recover_schedule_uses_backward_formula (coefficient firstTime : ℕ)
    (lags : List ℕ) (coefficients : Fin lags.length → ℤ)
    (record : ZMod modulus × (Fin lags.length → ZMod modulus)) :
    recoverSchedule coefficient firstTime lags coefficients record =
      backwardFormula (coefficient : ZMod modulus) firstTime
        (recoverLag coefficient lags coefficients record) := by
  simp only [recoverSchedule, backward_formula_eq_shift_inverse]

omit [NeZero modulus] in
/-- The explicit scheduled inverse returns the original state from every attained record. -/
theorem recover_schedule_from_bezout (coefficient firstTime : ℕ) (lags : List ℕ)
    (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ)
    (bezout : modulusCoefficient * modulus + ∑ index, coefficients index *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1)
    (state : ZMod modulus × ZMod modulus) :
    recoverSchedule coefficient firstTime lags coefficients
      (scheduleRecord coefficient firstTime lags state) = state := by
  change (shiftEquiv (coefficient : ZMod modulus) firstTime).symm
    (recoverLag coefficient lags coefficients
      (lagRecord coefficient lags (shiftEquiv (coefficient : ZMod modulus) firstTime state))) = state
  rw [recover_lag_from_bezout coefficient lags modulusCoefficient coefficients bezout,
    AddEquiv.symm_apply_apply]

omit [NeZero modulus] in
/-- Gcd one supplies integer coefficients and a working inverse for every initial state. -/
theorem exists_schedule_recovery (coefficient firstTime : ℕ) (lags : List ℕ)
    (recoverable : commonDivisor modulus (lagWeights coefficient lags) = 1) :
    ∃ (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ),
      (modulusCoefficient * modulus + ∑ index, coefficients index *
        ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1) ∧
      ∀ state : ZMod modulus × ZMod modulus,
        recoverSchedule coefficient firstTime lags coefficients
          (scheduleRecord coefficient firstTime lags state) = state := by
  obtain ⟨modulusCoefficient, coefficients, relation⟩ := schedule_bezout (modulus := modulus) coefficient lags
  rw [recoverable] at relation
  refine ⟨modulusCoefficient, coefficients, relation.symm, ?_⟩
  intro state
  exact recover_schedule_from_bezout coefficient firstTime lags modulusCoefficient coefficients relation.symm state

/-- Store the first coordinate and later coordinates as one finite record vector. -/
def recordVectorEquiv {R : Type*} [Add R] (count : ℕ) :
    (R × (Fin count → R)) ≃+ (Fin (count + 1) → R) where
  toFun readings := Fin.cons readings.1 readings.2
  invFun readings := (readings 0, fun index => readings index.succ)
  left_inv readings := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv readings := by
    funext index
    refine Fin.cases ?_ (fun index => ?_) index <;> simp
  map_add' first second := by
    funext index
    refine Fin.cases ?_ (fun index => ?_) index <;> simp

/-- The manuscript's record in the finite vector space with one slot per sample. -/
def vectorScheduleRecord (coefficient firstTime : ℕ) (lags : List ℕ) :
    (ZMod modulus × ZMod modulus) →+ (Fin (lags.length + 1) → ZMod modulus) :=
  (recordVectorEquiv lags.length).toAddMonoidHom.comp (scheduleRecord coefficient firstTime lags)

omit [NeZero modulus] in
/-- The first slot of the finite vector is the reading at the first acquisition time. -/
theorem vector_schedule_first_reading (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    vectorScheduleRecord coefficient firstTime lags state 0 =
      ((advance (coefficient : ZMod modulus))^[firstTime] state).1 := by
  exact schedule_first_reading coefficient firstTime lags state

omit [NeZero modulus] in
/-- Every later slot is the sensor reading at its actual absolute sample index. -/
theorem vector_schedule_later_reading (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) (index : Fin lags.length) :
    vectorScheduleRecord coefficient firstTime lags state index.succ =
      ((advance (coefficient : ZMod modulus))^[lags.get index + firstTime] state).1 := by
  change Fin.cons (α := fun _ => ZMod modulus) (scheduleRecord coefficient firstTime lags state).1
    (scheduleRecord coefficient firstTime lags state).2 index.succ = _
  rw [Fin.cons_succ]
  exact schedule_later_reading coefficient firstTime lags state index

omit [NeZero modulus] in
/-- Joining the record coordinates into a vector does not change its kernel. -/
theorem vector_schedule_kernel_eq (coefficient firstTime : ℕ) (lags : List ℕ) :
    (vectorScheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker =
      (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker := by
  ext state
  change recordVectorEquiv lags.length (scheduleRecord coefficient firstTime lags state) = 0 ↔
    scheduleRecord coefficient firstTime lags state = 0
  rw [← (recordVectorEquiv (R := ZMod modulus) lags.length).map_zero,
    (recordVectorEquiv (R := ZMod modulus) lags.length).injective.eq_iff]

/-- Exact fibre count for the manuscript's finite-vector record. -/
theorem vector_schedule_fibre_card (coefficient firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | vectorScheduleRecord coefficient firstTime lags candidate =
      vectorScheduleRecord coefficient firstTime lags state} =
        commonDivisor modulus (lagWeights coefficient lags) := by
  exact (Nat.card_congr ((vectorScheduleRecord coefficient firstTime lags).fiberEquivKer state)).trans
    (by rw [vector_schedule_kernel_eq, schedule_record_kernel_card])

/-- Exact full-recovery criterion for the finite-vector record. -/
theorem vector_schedule_injective_iff (coefficient firstTime : ℕ) (lags : List ℕ) :
    Function.Injective (vectorScheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _) ↔
      commonDivisor modulus (lagWeights coefficient lags) = 1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, vector_schedule_kernel_eq,
    AddMonoidHom.ker_eq_bot_iff, schedule_record_injective_iff]

/-- Exact attainable-image count for the finite-vector record. -/
theorem vector_schedule_image_card (coefficient firstTime : ℕ) (lags : List ℕ) :
    Nat.card (vectorScheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).range =
      modulus ^ 2 / commonDivisor modulus (lagWeights coefficient lags) := by
  have balance := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (vectorScheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _).ker
  have image := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange
      (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags)).toEquiv
  rw [image, vector_schedule_kernel_eq, schedule_record_kernel_card,
    Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card] at balance
  rw [pow_two]
  exact (Nat.div_eq_of_eq_mul_left (common_divisor_positive _) balance).symm

omit [NeZero modulus] in
/-- Decode every attained finite-vector record with the same integer coefficients. -/
theorem recover_vector_schedule_from_bezout (coefficient firstTime : ℕ) (lags : List ℕ)
    (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ)
    (bezout : modulusCoefficient * modulus + ∑ index, coefficients index *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1)
    (state : ZMod modulus × ZMod modulus) :
    recoverSchedule coefficient firstTime lags coefficients
      ((recordVectorEquiv lags.length).symm
        (vectorScheduleRecord coefficient firstTime lags state)) = state := by
  change recoverSchedule coefficient firstTime lags coefficients
    ((recordVectorEquiv lags.length).symm (recordVectorEquiv lags.length
      (scheduleRecord coefficient firstTime lags state))) = state
  rw [AddEquiv.symm_apply_apply]
  exact recover_schedule_from_bezout coefficient firstTime lags modulusCoefficient coefficients bezout state

omit [NeZero modulus] in
/-- Replaying the reconstructed state is an exact consistency test for a supplied record. -/
theorem schedule_record_consistency_iff (coefficient firstTime : ℕ) (lags : List ℕ)
    (modulusCoefficient : ℤ) (coefficients : Fin lags.length → ℤ)
    (bezout : modulusCoefficient * modulus + ∑ index, coefficients index *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1)
    (record : Fin (lags.length + 1) → ZMod modulus) :
    vectorScheduleRecord coefficient firstTime lags
        (recoverSchedule coefficient firstTime lags coefficients
          ((recordVectorEquiv lags.length).symm record)) = record ↔
      ∃ state : ZMod modulus × ZMod modulus,
        vectorScheduleRecord coefficient firstTime lags state = record := by
  constructor
  · intro consistent
    exact ⟨recoverSchedule coefficient firstTime lags coefficients
      ((recordVectorEquiv lags.length).symm record), consistent⟩
  · rintro ⟨state, rfl⟩
    rw [recover_vector_schedule_from_bezout coefficient firstTime lags
      modulusCoefficient coefficients bezout state]

end Continuance.ScheduledRecovery
