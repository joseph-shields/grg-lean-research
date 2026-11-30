import Continuance.SpinReadout.QuarterUnitary

/-!
# PUB05 opening mixed-state pair

The exact epsilon-one-fifth pair printed at the start of the paper.
Its positivity, marginals, prepared histories and figure formula are
separate obligations from the general three-setting minimum.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

def openingCorrelation : Correlation3 :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

noncomputable def openingTPlus : Correlation3 :=
  ![![1 / 5, 0, 0], ![0, 1 / 5, 0], ![0, 0, -1 / 5]]

noncomputable def openingTMinus : Correlation3 :=
  ![![-1 / 5, 0, 0], ![0, -1 / 5, 0], ![0, 0, 1 / 5]]

noncomputable def openingPlus : PairOperator :=
  blochDensity 0 0 openingTPlus

noncomputable def openingMinus : PairOperator :=
  blochDensity 0 0 openingTMinus

def openingPauliDirection : PairOperator :=
  pairPauli 0 0 + pairPauli 1 1 - pairPauli 2 2

private theorem opening_plus_correlation_sum :
    correlationBlochSum openingTPlus =
      (1 / 5 : ℂ) • openingPauliDirection := by
  simp [correlationBlochSum, openingTPlus,
    openingPauliDirection, Fin.sum_univ_three]
  module

theorem opening_plus_source_formula :
    openingPlus =
      (1 / 4 : ℂ) •
        ((1 : PairOperator) + (1 / 5 : ℂ) • openingPauliDirection) := by
  unfold openingPlus blochDensity
  simp only [firstBlochSum, secondBlochSum, Pi.zero_apply,
    Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    add_zero]
  rw [opening_plus_correlation_sum]

private theorem opening_minus_correlation_sum :
    correlationBlochSum openingTMinus =
      -(1 / 5 : ℂ) • openingPauliDirection := by
  simp [correlationBlochSum, openingTMinus,
    openingPauliDirection, Fin.sum_univ_three]
  module

theorem opening_minus_source_formula :
    openingMinus =
      (1 / 4 : ℂ) •
        ((1 : PairOperator) - (1 / 5 : ℂ) • openingPauliDirection) := by
  unfold openingMinus blochDensity
  simp only [firstBlochSum, secondBlochSum, Pi.zero_apply,
    Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero]
  rw [opening_minus_correlation_sum]
  simp only [sub_eq_add_neg, neg_smul]

private noncomputable def openingPlusPositiveSum : PairOperator :=
  (2 / 5 : ℝ) • (1 : PairOperator) +
  (1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 0 0) +
  (1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 1 1) +
  (1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 2 2)

private noncomputable def openingMinusPositiveSum : PairOperator :=
  (2 / 5 : ℝ) • (1 : PairOperator) +
  (1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 0 0) +
  (1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 1 1) +
  (1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 2 2)

private theorem opening_plus_positive_sum_eq :
    openingPlus =
      (1 / 4 : ℝ) • openingPlusPositiveSum := by
  rw [opening_plus_source_formula]
  ext p q
  simp only [openingPlusPositiveSum, openingPauliDirection,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Complex.real_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

private theorem opening_minus_positive_sum_eq :
    openingMinus =
      (1 / 4 : ℝ) • openingMinusPositiveSum := by
  rw [opening_minus_source_formula]
  ext p q
  simp only [openingMinusPositiveSum, openingPauliDirection,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Complex.real_smul]
  simp only [smul_eq_mul]
  push_cast
  ring

private theorem opening_plus_positive_sum_pos :
    openingPlusPositiveSum.PosSemidef := by
  unfold openingPlusPositiveSum
  have h0 : ((2 / 5 : ℝ) • (1 : PairOperator)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have h1 : ((1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 0 0)).PosSemidef :=
    (one_add_pair_pauli_posSemidef 0 0).smul (by norm_num)
  have h2 : ((1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 1 1)).PosSemidef :=
    (one_add_pair_pauli_posSemidef 1 1).smul (by norm_num)
  have h3 : ((1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 2 2)).PosSemidef :=
    (one_sub_pair_pauli_posSemidef 2 2).smul (by norm_num)
  exact ((h0.add h1).add h2).add h3

private theorem opening_minus_positive_sum_pos :
    openingMinusPositiveSum.PosSemidef := by
  unfold openingMinusPositiveSum
  have h0 : ((2 / 5 : ℝ) • (1 : PairOperator)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have h1 : ((1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 0 0)).PosSemidef :=
    (one_sub_pair_pauli_posSemidef 0 0).smul (by norm_num)
  have h2 : ((1 / 5 : ℝ) • ((1 : PairOperator) - pairPauli 1 1)).PosSemidef :=
    (one_sub_pair_pauli_posSemidef 1 1).smul (by norm_num)
  have h3 : ((1 / 5 : ℝ) • ((1 : PairOperator) + pairPauli 2 2)).PosSemidef :=
    (one_add_pair_pauli_posSemidef 2 2).smul (by norm_num)
  exact ((h0.add h1).add h2).add h3

theorem opening_plus_posSemidef : openingPlus.PosSemidef := by
  rw [opening_plus_positive_sum_eq]
  exact opening_plus_positive_sum_pos.smul (by norm_num)

theorem opening_minus_posSemidef : openingMinus.PosSemidef := by
  rw [opening_minus_positive_sum_eq]
  exact opening_minus_positive_sum_pos.smul (by norm_num)

theorem opening_plus_trace_one : Matrix.trace openingPlus = 1 := by
  exact bloch_density_trace_one 0 0 openingTPlus

theorem opening_minus_trace_one : Matrix.trace openingMinus = 1 := by
  exact bloch_density_trace_one 0 0 openingTMinus

theorem opening_plus_marginals :
    firstBlochOf openingPlus = 0 ∧ secondBlochOf openingPlus = 0 := by
  simp [openingPlus]

theorem opening_minus_marginals :
    firstBlochOf openingMinus = 0 ∧ secondBlochOf openingMinus = 0 := by
  simp [openingMinus]

theorem opening_pair_distinct : openingPlus ≠ openingMinus := by
  intro h
  have ht := congrArg (fun ρ : PairOperator => correlationBlochOf ρ 0 0) h
  simp only [openingPlus, openingMinus,
    correlation_bloch_of_bloch_density] at ht
  norm_num [openingTPlus, openingTMinus] at ht

private theorem opening_plus_identity_oriented :
    orientedCorrelation openingTPlus = 0 := by
  funext i
  fin_cases i <;> simp [orientedCorrelation, openingTPlus]

private theorem opening_minus_identity_oriented :
    orientedCorrelation openingTMinus = 0 := by
  funext i
  fin_cases i <;> simp [orientedCorrelation, openingTMinus]

theorem opening_plus_identity_history (phase : ℝ) :
    preparedHistory 1 0 0 openingTPlus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_plus_identity_oriented]

theorem opening_minus_identity_history (phase : ℝ) :
    preparedHistory 1 0 0 openingTMinus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_minus_identity_oriented]

private theorem opening_plus_x_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisX * openingTPlus) = 0 := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisX,
      openingTPlus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

private theorem opening_minus_x_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisX * openingTMinus) = 0 := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisX,
      openingTMinus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

private theorem opening_plus_y_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisY * openingTPlus) = 0 := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisY,
      openingTPlus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

private theorem opening_minus_y_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisY * openingTMinus) = 0 := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisY,
      openingTMinus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

private theorem opening_plus_z_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisZ * openingTPlus) =
      ![0, 0, 1 / 5] := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisZ,
      openingTPlus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

private theorem opening_minus_z_oriented :
    orientedCorrelation (rotationAbout (Real.pi / 2) axisZ * openingTMinus) =
      ![0, 0, -(1 / 5)] := by
  simp only [orientedCorrelation, Matrix.mul_apply]
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, rotationAbout, rotationAxis, axisZ,
      openingTMinus, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem opening_plus_x_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisX) 0 0 openingTPlus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_plus_x_oriented]

theorem opening_minus_x_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisX) 0 0 openingTMinus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_minus_x_oriented]

theorem opening_plus_y_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisY) 0 0 openingTPlus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_plus_y_oriented]

theorem opening_minus_y_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisY) 0 0 openingTMinus phase = 0 := by
  funext i
  simp [preparedHistory, freeHistory, opening_minus_y_oriented]

theorem opening_plus_z_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisZ) 0 0 openingTPlus phase =
      ![0, 0, (1 / 5) * Real.sin phase] := by
  funext i
  fin_cases i <;>
    simp [preparedHistory, freeHistory, opening_plus_z_oriented,
      Matrix.zero_mulVec, mul_comm]

theorem opening_minus_z_history (phase : ℝ) :
    preparedHistory (rotationAbout (Real.pi / 2) axisZ) 0 0 openingTMinus phase =
      ![0, 0, -(1 / 5) * Real.sin phase] := by
  funext i
  fin_cases i <;>
    simp [preparedHistory, freeHistory, opening_minus_z_oriented,
      Matrix.zero_mulVec, mul_comm]

/-- The paper's four preparations are actual first-spin unitaries,
not just abstract rotations of Bloch coordinates. -/
theorem opening_pair_physical_histories (phase : ℝ) :
    physicalPreparedHistory 1 openingPlus phase = 0 ∧
    physicalPreparedHistory 1 openingMinus phase = 0 ∧
    physicalPreparedHistory quarterSpinX openingPlus phase = 0 ∧
    physicalPreparedHistory quarterSpinX openingMinus phase = 0 ∧
    physicalPreparedHistory quarterSpinY openingPlus phase = 0 ∧
    physicalPreparedHistory quarterSpinY openingMinus phase = 0 ∧
    physicalPreparedHistory quarterSpinZ openingPlus phase =
      ![0, 0, (1 / 5) * Real.sin phase] ∧
    physicalPreparedHistory quarterSpinZ openingMinus phase =
      ![0, 0, -(1 / 5) * Real.sin phase] := by
  have hident : (1 : SpinOperator).conjTranspose * 1 = 1 := by simp
  constructor
  · rw [physical_prepared_history_eq 1 1 identity_pauli_represents hident
      openingPlus opening_plus_posSemidef opening_plus_trace_one phase]
    simpa [openingPlus] using opening_plus_identity_history phase
  constructor
  · rw [physical_prepared_history_eq 1 1 identity_pauli_represents hident
      openingMinus opening_minus_posSemidef opening_minus_trace_one phase]
    simpa [openingMinus] using opening_minus_identity_history phase
  constructor
  · rw [physical_prepared_history_eq quarterSpinX
      (rotationAbout (Real.pi / 2) axisX) quarter_spin_x_represents
      quarter_spin_x_unitary openingPlus opening_plus_posSemidef
      opening_plus_trace_one phase]
    simpa [openingPlus] using opening_plus_x_history phase
  constructor
  · rw [physical_prepared_history_eq quarterSpinX
      (rotationAbout (Real.pi / 2) axisX) quarter_spin_x_represents
      quarter_spin_x_unitary openingMinus opening_minus_posSemidef
      opening_minus_trace_one phase]
    simpa [openingMinus] using opening_minus_x_history phase
  constructor
  · rw [physical_prepared_history_eq quarterSpinY
      (rotationAbout (Real.pi / 2) axisY) quarter_spin_y_represents
      quarter_spin_y_unitary openingPlus opening_plus_posSemidef
      opening_plus_trace_one phase]
    simpa [openingPlus] using opening_plus_y_history phase
  constructor
  · rw [physical_prepared_history_eq quarterSpinY
      (rotationAbout (Real.pi / 2) axisY) quarter_spin_y_represents
      quarter_spin_y_unitary openingMinus opening_minus_posSemidef
      opening_minus_trace_one phase]
    simpa [openingMinus] using opening_minus_y_history phase
  constructor
  · rw [physical_prepared_history_eq quarterSpinZ
      (rotationAbout (Real.pi / 2) axisZ) quarter_spin_z_represents
      quarter_spin_z_unitary openingPlus opening_plus_posSemidef
      opening_plus_trace_one phase]
    simpa [openingPlus] using opening_plus_z_history phase
  · rw [physical_prepared_history_eq quarterSpinZ
      (rotationAbout (Real.pi / 2) axisZ) quarter_spin_z_represents
      quarter_spin_z_unitary openingMinus opening_minus_posSemidef
      opening_minus_trace_one phase]
    simpa [openingMinus] using opening_minus_z_history phase

end Continuance.SpinReadout
