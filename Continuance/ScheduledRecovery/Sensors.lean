import Continuance.ScheduledRecovery.Fibres
import Continuance.NumberOcean.QuadraticQuotient

/-!
# Sensor obstruction and coordinate equivalence

Source: PUB02, Proposition 3.1. The coordinate map uses the first two
consecutive readings. It commutes with the recurrence. Its exact recovery
criterion over every finite modular ring follows from an explicit inverse
and finite injectivity, without a field assumption at composite moduli.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

variable {R : Type*} [CommRing R]

/-- The fixed scalar sensor applied to one state. -/
def sensorReading (first second : R) : (R × R) →+ R where
  toFun state := first * state.1 + second * state.2
  map_zero' := by simp
  map_add' left right := by dsimp; ring

/-- The two consecutive temporal readings, as retained coordinates. -/
def sensorCoordinates (coefficient first second : R) : (R × R) →+ (R × R) where
  toFun state := (first * state.1 + second * state.2,
    second * state.1 + (first + coefficient * second) * state.2)
  map_zero' := by ext <;> simp
  map_add' left right := by ext <;> dsimp <;> ring

/-- The matrix whose rows are the sensor and its one-step temporal row. -/
def sensorMatrix (coefficient first second : R) : Matrix (Fin 2) (Fin 2) R :=
  !![first, second; second, first + coefficient * second]

/-- The actual determinant is the manuscript's sensor-obstruction polynomial. -/
theorem sensor_matrix_determinant (coefficient first second : R) :
    Matrix.det (sensorMatrix coefficient first second) =
      orientedArea coefficient (first, second) := by
  simp only [sensorMatrix, Matrix.det_fin_two_of, orientedArea]
  ring

/-- The sensor matrix is a polynomial in the recurrence matrix. -/
theorem sensor_matrix_polynomial (coefficient first second : R) :
    sensorMatrix coefficient first second =
      first • (1 : Matrix (Fin 2) (Fin 2) R) + second • updateMatrix coefficient := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sensorMatrix, updateMatrix]
  all_goals ring

/-- The retained coordinates really are the readings at times zero and one. -/
theorem sensor_coordinates_are_two_readings (coefficient first second : R) (state : R × R) :
    sensorCoordinates coefficient first second state =
      (sensorReading first second state, sensorReading first second (advance coefficient state)) := by
  apply Prod.ext
  · rfl
  · dsimp [sensorCoordinates, sensorReading, advance]
    ring

/-- The sensor-coordinate map commutes with one update. -/
theorem sensor_coordinates_commute (coefficient first second : R) (state : R × R) :
    sensorCoordinates coefficient first second (advance coefficient state) =
      advance coefficient (sensorCoordinates coefficient first second state) := by
  ext <;> dsimp [sensorCoordinates, advance] <;> ring

/-- The same coordinate correspondence holds after any number of updates. -/
theorem sensor_coordinates_iterate (coefficient first second : R)
    (time : ℕ) (state : R × R) :
    sensorCoordinates coefficient first second ((advance coefficient)^[time] state) =
      (advance coefficient)^[time] (sensorCoordinates coefficient first second state) := by
  induction time with
  | zero => rfl
  | succ time induction_hypothesis =>
      rw [Function.iterate_succ_apply', sensor_coordinates_commute,
        induction_hypothesis, Function.iterate_succ_apply']

/-- Every temporal scalar reading becomes the first coordinate of the transformed state. -/
theorem sensor_temporal_coordinate_equivalence (coefficient first second : R)
    (time : ℕ) (state : R × R) :
    sensorReading first second ((advance coefficient)^[time] state) =
      ((advance coefficient)^[time] (sensorCoordinates coefficient first second state)).1 := by
  change (sensorCoordinates coefficient first second ((advance coefficient)^[time] state)).1 = _
  rw [sensor_coordinates_iterate]

/-- All positive-time readings lie in the span of the first two temporal readings. -/
theorem sensor_temporal_span (coefficient first second : R) (time : ℕ) (state : R × R) :
    sensorReading first second ((advance coefficient)^[time + 1] state) =
      recurrenceCoefficient coefficient (time + 1) * sensorReading first second (advance coefficient state) +
        recurrenceCoefficient coefficient time * sensorReading first second state := by
  rw [recurrence_operator_power]
  dsimp [sensorReading]
  ring

/-- The complete output at every nonnegative update index. -/
def sensorHistory (coefficient first second : R) (state : R × R) : ℕ → R :=
  fun time => sensorReading first second ((advance coefficient)^[time] state)

/-- Equality of every temporal reading is exactly equality of the two retained coordinates. -/
theorem sensor_history_eq_iff (coefficient first second : R) (left right : R × R) :
    sensorHistory coefficient first second left = sensorHistory coefficient first second right ↔
      sensorCoordinates coefficient first second left = sensorCoordinates coefficient first second right := by
  constructor
  · intro histories
    have first_reading := congrFun histories 0
    have second_reading := congrFun histories 1
    rw [sensor_coordinates_are_two_readings, sensor_coordinates_are_two_readings]
    apply Prod.ext
    · simpa [sensorHistory] using first_reading
    · simpa [sensorHistory] using second_reading
  · intro coordinates
    funext time
    dsimp [sensorHistory]
    rw [sensor_temporal_coordinate_equivalence, sensor_temporal_coordinate_equivalence, coordinates]

/-- Full temporal recovery is equivalent to injectivity of the two-reading coordinate map. -/
theorem sensor_history_injective_iff (coefficient first second : R) :
    Function.Injective (sensorHistory coefficient first second) ↔
      Function.Injective (sensorCoordinates coefficient first second) := by
  constructor
  · intro history_injective left right coordinates
    exact history_injective ((sensor_history_eq_iff coefficient first second left right).mpr coordinates)
  · intro coordinates_injective left right histories
    exact coordinates_injective ((sensor_history_eq_iff coefficient first second left right).mp histories)

/-- Adjugate recovery using any explicit inverse of the sensor determinant. -/
def restoreSensor (coefficient first second inverseDeterminant : R) (readings : R × R) : R × R :=
  (inverseDeterminant * ((first + coefficient * second) * readings.1 - second * readings.2),
   inverseDeterminant * (-second * readings.1 + first * readings.2))

/-- The explicit inverse returns every original state. -/
theorem restore_sensor_coordinates (coefficient first second inverseDeterminant : R)
    (inverse : inverseDeterminant * orientedArea coefficient (first, second) = 1) (state : R × R) :
    restoreSensor coefficient first second inverseDeterminant
      (sensorCoordinates coefficient first second state) = state := by
  apply Prod.ext
  · dsimp [restoreSensor, sensorCoordinates]
    dsimp [orientedArea] at inverse
    linear_combination state.1 * inverse
  · dsimp [restoreSensor, sensorCoordinates]
    dsimp [orientedArea] at inverse
    linear_combination state.2 * inverse

/-- The explicit inverse also returns every pair of readings. -/
theorem sensor_restore_coordinates (coefficient first second inverseDeterminant : R)
    (inverse : inverseDeterminant * orientedArea coefficient (first, second) = 1) (readings : R × R) :
    sensorCoordinates coefficient first second
      (restoreSensor coefficient first second inverseDeterminant readings) = readings := by
  apply Prod.ext
  · dsimp [restoreSensor, sensorCoordinates]
    dsimp [orientedArea] at inverse
    linear_combination readings.1 * inverse
  · dsimp [restoreSensor, sensorCoordinates]
    dsimp [orientedArea] at inverse
    linear_combination readings.2 * inverse

/-- An invertible sensor-coordinate representation over the actual modular ring. -/
def sensorEquiv {modulus : ℕ} (coefficient first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea coefficient (first, second))) :
    (ZMod modulus × ZMod modulus) ≃+ (ZMod modulus × ZMod modulus) where
  toFun := sensorCoordinates coefficient first second
  invFun := restoreSensor coefficient first second (orientedArea coefficient (first, second))⁻¹
  left_inv := restore_sensor_coordinates coefficient first second _ (ZMod.inv_mul_of_unit _ determinant_unit)
  right_inv := sensor_restore_coordinates coefficient first second _ (ZMod.inv_mul_of_unit _ determinant_unit)
  map_add' := (sensorCoordinates coefficient first second).map_add

/-- Finite injectivity forces the sensor determinant to be a unit, even at composite moduli. -/
theorem sensor_coordinates_unit_of_injective {modulus : ℕ} [NeZero modulus]
    (coefficient first second : ZMod modulus)
    (injective : Function.Injective (sensorCoordinates coefficient first second)) :
    IsUnit (orientedArea coefficient (first, second)) := by
  have surjective := Finite.surjective_of_injective injective
  obtain ⟨left, left_eq⟩ := surjective (1, 0)
  obtain ⟨right, right_eq⟩ := surjective (0, 1)
  let inverseMatrix : Matrix (Fin 2) (Fin 2) (ZMod modulus) :=
    !![left.1, right.1; left.2, right.2]
  have product : sensorMatrix coefficient first second * inverseMatrix = 1 := by
    have columns : sensorMatrix coefficient first second * inverseMatrix =
        !![(sensorCoordinates coefficient first second left).1,
            (sensorCoordinates coefficient first second right).1;
           (sensorCoordinates coefficient first second left).2,
            (sensorCoordinates coefficient first second right).2] := by
      dsimp only [sensorMatrix, inverseMatrix]
      rw [Matrix.mul_fin_two]
      rfl
    rw [columns, left_eq, right_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply IsUnit.of_mul_eq_one (Matrix.det inverseMatrix)
  rw [← sensor_matrix_determinant, ← Matrix.det_mul, product]
  simp

/-- The exact two-reading recovery criterion over a positive modular ring. -/
theorem sensor_coordinates_injective_iff_unit {modulus : ℕ} [NeZero modulus]
    (coefficient first second : ZMod modulus) :
    Function.Injective (sensorCoordinates coefficient first second) ↔
      IsUnit (orientedArea coefficient (first, second)) := by
  constructor
  · exact sensor_coordinates_unit_of_injective coefficient first second
  · intro determinant_unit
    exact (sensorEquiv coefficient first second determinant_unit).injective

/-- The manuscript's gcd form of the complete temporal recovery criterion. -/
theorem sensor_history_injective_iff_gcd {modulus : ℕ} [NeZero modulus]
    (coefficient first second : ZMod modulus) :
    Function.Injective (sensorHistory coefficient first second) ↔
      Nat.gcd modulus (orientedArea coefficient (first, second)).val = 1 := by
  rw [sensor_history_injective_iff, sensor_coordinates_injective_iff_unit, residue_is_unit_iff_gcd]

/-- A nonunit determinant leaves a nonzero state difference invisible for all time. -/
theorem sensor_nonunit_invisible_difference {modulus : ℕ} [NeZero modulus]
    (coefficient first second : ZMod modulus)
    (nonunit : ¬ IsUnit (orientedArea coefficient (first, second))) :
    ∃ difference : ZMod modulus × ZMod modulus, difference ≠ 0 ∧
      ∀ state : ZMod modulus × ZMod modulus,
        sensorHistory coefficient first second (state + difference) = sensorHistory coefficient first second state := by
  have noninjective : ¬ Function.Injective (sensorCoordinates coefficient first second) :=
    fun injective => nonunit (sensor_coordinates_unit_of_injective coefficient first second injective)
  obtain ⟨left, right, same, different⟩ := Function.not_injective_iff.mp noninjective
  refine ⟨left - right, sub_ne_zero.mpr different, ?_⟩
  intro state
  apply (sensor_history_eq_iff coefficient first second _ _).mpr
  rw [map_add, map_sub, same, sub_self, add_zero]

/-- A finite schedule for the fixed sensor, at its actual first time and later lags. -/
def sensorSchedule {modulus : ℕ} (coefficient : ℕ) (first second : ZMod modulus)
    (firstTime : ℕ) (lags : List ℕ) (state : ZMod modulus × ZMod modulus) :
    Fin (lags.length + 1) → ZMod modulus :=
  Fin.cons (sensorHistory (coefficient : ZMod modulus) first second state firstTime)
    (fun index => sensorHistory (coefficient : ZMod modulus) first second state (lags.get index + firstTime))

/-- Every scheduled sensor vector equals the first-coordinate record after the same coordinate change. -/
theorem sensor_schedule_coordinate_equivalence {modulus : ℕ}
    (coefficient : ℕ) (first second : ZMod modulus) (firstTime : ℕ) (lags : List ℕ)
    (state : ZMod modulus × ZMod modulus) :
    sensorSchedule coefficient first second firstTime lags state =
      vectorScheduleRecord coefficient firstTime lags
        (sensorCoordinates (coefficient : ZMod modulus) first second state) := by
  funext index
  refine Fin.cases ?_ (fun index => ?_) index
  · change sensorHistory (coefficient : ZMod modulus) first second state firstTime = _
    rw [vector_schedule_first_reading]
    exact sensor_temporal_coordinate_equivalence _ _ _ _ _
  · change sensorHistory (coefficient : ZMod modulus) first second state (lags.get index + firstTime) =
      vectorScheduleRecord coefficient firstTime lags
        (sensorCoordinates (coefficient : ZMod modulus) first second state) index.succ
    rw [vector_schedule_later_reading]
    exact sensor_temporal_coordinate_equivalence _ _ _ _ _

/-- No acquisition schedule can repair a sensor with a nonunit determinant. -/
theorem sensor_nonunit_no_schedule {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (first second : ZMod modulus)
    (nonunit : ¬ IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) :
    ¬ Function.Injective (sensorSchedule coefficient first second firstTime lags) := by
  obtain ⟨difference, nonzero, invisible⟩ := sensor_nonunit_invisible_difference _ _ _ nonunit
  intro injective
  have same : sensorSchedule coefficient first second firstTime lags difference =
      sensorSchedule coefficient first second firstTime lags 0 := by
    have all_times := invisible 0
    simp only [zero_add] at all_times
    dsimp only [sensorSchedule]
    rw [all_times]
  exact nonzero (injective same)


/-- The actual two-by-two matrices commute, as do their coordinate functions. -/
theorem sensor_matrix_commutes (coefficient first second : R) :
    sensorMatrix coefficient first second * updateMatrix coefficient =
      updateMatrix coefficient * sensorMatrix coefficient first second := by
  simp only [sensorMatrix, updateMatrix, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- An invertible sensor preserves the entire attained set of scheduled records. -/
theorem sensor_schedule_range {modulus : ℕ}
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) :
    Set.range (sensorSchedule coefficient first second firstTime lags) =
      Set.range (vectorScheduleRecord (modulus := modulus) coefficient firstTime lags) := by
  ext record
  constructor
  · rintro ⟨state, rfl⟩
    exact ⟨sensorCoordinates (coefficient : ZMod modulus) first second state,
      (sensor_schedule_coordinate_equivalence coefficient first second firstTime lags state).symm⟩
  · rintro ⟨state, rfl⟩
    obtain ⟨original, same⟩ := (sensorEquiv (coefficient : ZMod modulus) first second determinant_unit).surjective state
    refine ⟨original, ?_⟩
    rw [sensor_schedule_coordinate_equivalence]
    exact congrArg (vectorScheduleRecord coefficient firstTime lags) same

/-- Each supplied record has exactly the same fibre after the coordinate change. -/
def sensorFibreEquiv {modulus : ℕ}
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) (record : Fin (lags.length + 1) → ZMod modulus) :
    {state | sensorSchedule coefficient first second firstTime lags state = record} ≃
      {state | vectorScheduleRecord coefficient firstTime lags state = record} where
  toFun state := ⟨sensorEquiv (coefficient : ZMod modulus) first second determinant_unit state.val,
    (sensor_schedule_coordinate_equivalence coefficient first second firstTime lags state.val).symm.trans state.property⟩
  invFun state := ⟨(sensorEquiv (coefficient : ZMod modulus) first second determinant_unit).symm state.val, by
    change sensorSchedule coefficient first second firstTime lags
      ((sensorEquiv (coefficient : ZMod modulus) first second determinant_unit).symm state.val) = record
    rw [sensor_schedule_coordinate_equivalence]
    change vectorScheduleRecord coefficient firstTime lags
      (sensorEquiv (coefficient : ZMod modulus) first second determinant_unit
        ((sensorEquiv (coefficient : ZMod modulus) first second determinant_unit).symm state.val)) = record
    rw [AddEquiv.apply_symm_apply]
    exact state.property⟩
  left_inv state := by apply Subtype.ext; exact AddEquiv.symm_apply_apply _ _
  right_inv state := by apply Subtype.ext; exact AddEquiv.apply_symm_apply _ _

/-- The exact scheduled ambiguity count transports to any sensor with unit determinant. -/
theorem sensor_schedule_fibre_card {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | sensorSchedule coefficient first second firstTime lags candidate =
      sensorSchedule coefficient first second firstTime lags state} =
        commonDivisor modulus (lagWeights coefficient lags) := by
  rw [Nat.card_congr (sensorFibreEquiv coefficient first second determinant_unit firstTime lags
    (sensorSchedule coefficient first second firstTime lags state)),
    sensor_schedule_coordinate_equivalence coefficient first second firstTime lags state]
  exact vector_schedule_fibre_card coefficient firstTime lags _

/-- The schedule's gcd recovery criterion is unchanged for an invertible sensor. -/
theorem sensor_schedule_injective_iff {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) :
    Function.Injective (sensorSchedule coefficient first second firstTime lags) ↔
      commonDivisor modulus (lagWeights coefficient lags) = 1 := by
  have correspondence : sensorSchedule coefficient first second firstTime lags =
      (vectorScheduleRecord coefficient firstTime lags) ∘
        (sensorEquiv (coefficient : ZMod modulus) first second determinant_unit) := by
    funext state
    exact sensor_schedule_coordinate_equivalence coefficient first second firstTime lags state
  rw [correspondence, EquivLike.injective_comp, vector_schedule_injective_iff]

/-- All pairs of records arising from distinct states survive the coordinate change exactly. -/
theorem sensor_distinct_record_pairs {modulus : ℕ}
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ)
    (leftRecord rightRecord : Fin (lags.length + 1) → ZMod modulus) :
    (∃ left right, left ≠ right ∧
      sensorSchedule coefficient first second firstTime lags left = leftRecord ∧
      sensorSchedule coefficient first second firstTime lags right = rightRecord) ↔
    (∃ left right, left ≠ right ∧
      vectorScheduleRecord coefficient firstTime lags left = leftRecord ∧
      vectorScheduleRecord coefficient firstTime lags right = rightRecord) := by
  let changeCoordinates := sensorEquiv (coefficient : ZMod modulus) first second determinant_unit
  constructor
  · rintro ⟨left, right, different, left_eq, right_eq⟩
    refine ⟨changeCoordinates left, changeCoordinates right,
      fun same => different (changeCoordinates.injective same), ?_, ?_⟩
    · exact (sensor_schedule_coordinate_equivalence coefficient first second firstTime lags left).symm.trans left_eq
    · exact (sensor_schedule_coordinate_equivalence coefficient first second firstTime lags right).symm.trans right_eq
  · rintro ⟨left, right, different, left_eq, right_eq⟩
    refine ⟨changeCoordinates.symm left, changeCoordinates.symm right,
      fun same => different (changeCoordinates.symm.injective same), ?_, ?_⟩
    · rw [sensor_schedule_coordinate_equivalence]
      change vectorScheduleRecord coefficient firstTime lags (changeCoordinates (changeCoordinates.symm left)) = leftRecord
      rw [AddEquiv.apply_symm_apply]
      exact left_eq
    · rw [sensor_schedule_coordinate_equivalence]
      change vectorScheduleRecord coefficient firstTime lags (changeCoordinates (changeCoordinates.symm right)) = rightRecord
      rw [AddEquiv.apply_symm_apply]
      exact right_eq

/-- At modulus 89 this sensor is singular, although the original recurrence is reversible. -/
theorem modulo89_sensor_determinant : orientedArea (1 : ZMod 89) (1, 10) = 0 := by decide

/-- The nonzero difference from the manuscript is invisible in both retained coordinates. -/
theorem modulo89_sensor_invisible_coordinates :
    ((79, 1) : ZMod 89 × ZMod 89) ≠ 0 ∧
      sensorCoordinates (1 : ZMod 89) 1 10 (79, 1) = 0 := by decide

/-- The manuscript's invisible difference has zero sensor output at every time. -/
theorem modulo89_sensor_invisible_all_times (time : ℕ) :
    sensorHistory (1 : ZMod 89) 1 10 (79, 1) time = 0 := by
  have histories := (sensor_history_eq_iff (1 : ZMod 89) 1 10 (79, 1) 0).mpr
    (modulo89_sensor_invisible_coordinates.2.trans (map_zero _).symm)
  have reading := congrFun histories time
  have zero_state : (advance (1 : ZMod 89))^[time] 0 = 0 := by
    clear reading
    induction time with
    | zero => rfl
    | succ time induction_hypothesis =>
        rw [Function.iterate_succ_apply', induction_hypothesis]
        simp [advance]
  simpa [sensorHistory, zero_state, sensorReading] using reading

/-- One update multiplies this particular scalar reading by ten. -/
theorem modulo89_sensor_eigen_reading (state : ZMod 89 × ZMod 89) :
    sensorReading (1 : ZMod 89) 10 (advance 1 state) =
      10 * sensorReading (1 : ZMod 89) 10 state := by
  have root : (10 : ZMod 89) * 10 = 11 := by decide
  dsimp [sensorReading, advance]
  linear_combination -state.2 * root

/-- Every later reading is determined by the first one, with no time bound. -/
theorem modulo89_sensor_history_formula (time : ℕ) (state : ZMod 89 × ZMod 89) :
    sensorHistory (1 : ZMod 89) 1 10 state time =
      (10 : ZMod 89) ^ time * sensorReading (1 : ZMod 89) 10 state := by
  induction time with
  | zero => simp [sensorHistory]
  | succ time induction_hypothesis =>
      dsimp only [sensorHistory] at *
      rw [Function.iterate_succ_apply', modulo89_sensor_eigen_reading, induction_hypothesis, pow_succ]
      ring


/-- The attained-image count is unchanged, including the one-sample convention. -/
theorem sensor_schedule_image_card {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) :
    Nat.card (Set.range (sensorSchedule coefficient first second firstTime lags)) =
      modulus ^ 2 / commonDivisor modulus (lagWeights coefficient lags) := by
  rw [sensor_schedule_range coefficient first second determinant_unit firstTime lags,
    ← AddMonoidHom.coe_range]
  exact vector_schedule_image_card coefficient firstTime lags

/-- Decode the transformed state by the schedule inverse, then undo the sensor coordinates. -/
theorem recover_sensor_schedule_from_bezout {modulus : ℕ}
    (coefficient : ℕ) (first second : ZMod modulus)
    (determinant_unit : IsUnit (orientedArea (coefficient : ZMod modulus) (first, second)))
    (firstTime : ℕ) (lags : List ℕ) (modulusCoefficient : ℤ)
    (coefficients : Fin lags.length → ℤ)
    (bezout : modulusCoefficient * modulus + ∑ index, coefficients index *
      ((recurrenceCoefficient coefficient (lags.get index) : ℕ) : ℤ) = 1)
    (state : ZMod modulus × ZMod modulus) :
    (sensorEquiv (coefficient : ZMod modulus) first second determinant_unit).symm
      (recoverSchedule coefficient firstTime lags coefficients
        ((recordVectorEquiv lags.length).symm
          (sensorSchedule coefficient first second firstTime lags state))) = state := by
  rw [sensor_schedule_coordinate_equivalence,
    recover_vector_schedule_from_bezout coefficient firstTime lags modulusCoefficient coefficients bezout]
  exact AddEquiv.symm_apply_apply _ _

end Continuance.ScheduledRecovery
