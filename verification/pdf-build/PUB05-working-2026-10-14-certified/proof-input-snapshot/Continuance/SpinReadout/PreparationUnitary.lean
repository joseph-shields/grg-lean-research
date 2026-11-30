import Continuance.SpinReadout.RotationFrame

/-!
# PUB05 Theorem 4.2: first-spin unitary preparation

The source specifies a first-spin unitary represented by a Bloch
rotation. This module connects its Pauli action to the prepared
two-spin density and readout records.
-/

namespace Continuance.SpinReadout

open scoped Kronecker ComplexOrder

/-- Apply a supplied one-spin unitary to the first spin before free
evolution. -/
noncomputable def firstSpinPrepared (V : SpinOperator)
    (ρ : PairOperator) : PairOperator :=
  firstSlot V * ρ * firstSlot V.conjTranspose

/-- `R` is the Bloch rotation represented by `V`, in the source's
active convention. The relation is stated on all three Pauli
observables and is a checkable matrix equation. -/
noncomputable def PauliRepresents (V : SpinOperator)
    (R : Correlation3) : Prop :=
  ∀ i : Fin 3,
    V.conjTranspose * pauliAt i * V =
      ∑ j : Fin 3, (R i j : ℂ) • pauliAt j

/-- Cyclicity moves the preparation matrices from the state to any
tested observable. This identity does not need unitarity. -/
theorem first_spin_prepared_trace (V : SpinOperator)
    (ρ O : PairOperator) :
    Matrix.trace (firstSpinPrepared V ρ * O) =
      Matrix.trace (ρ *
        (firstSlot V.conjTranspose * O * firstSlot V)) := by
  let W := firstSlot V
  let U := firstSlot V.conjTranspose
  change Matrix.trace ((W * ρ * U) * O) =
    Matrix.trace (ρ * (U * O * W))
  calc
    Matrix.trace ((W * ρ * U) * O) =
        Matrix.trace ((W * ρ) * (U * O)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace ((U * O) * (W * ρ)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U * O * W) * ρ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (ρ * (U * O * W)) :=
      Matrix.trace_mul_comm _ _

theorem first_slot_conjugate_pauli (V : SpinOperator) (i : Fin 3) :
    firstSlot V.conjTranspose * firstSlot (pauliAt i) *
      firstSlot V =
        firstSlot (V.conjTranspose * pauliAt i * V) := by
  simp only [firstSlot, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]

theorem first_slot_conjugate_second (V : SpinOperator)
    (hunit : V.conjTranspose * V = 1) (j : Fin 3) :
    firstSlot V.conjTranspose * secondSlot (pauliAt j) *
      firstSlot V = secondSlot (pauliAt j) := by
  simp only [firstSlot, secondSlot, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rw [hunit]

theorem first_slot_conjugate_pair (V : SpinOperator)
    (i j : Fin 3) :
    firstSlot V.conjTranspose * pairPauli i j * firstSlot V =
      (V.conjTranspose * pauliAt i * V) ⊗ₖ pauliAt j := by
  simp only [firstSlot, pairPauli, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

private theorem first_slot_pauli_representation (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R) (i : Fin 3) :
    firstSlot V.conjTranspose * firstSlot (pauliAt i) * firstSlot V =
      ∑ j : Fin 3, (R i j : ℂ) • firstSlot (pauliAt j) := by
  rw [first_slot_conjugate_pauli, hrep i]
  simp only [firstSlot, Fin.sum_univ_three, Matrix.add_kronecker,
    Matrix.smul_kronecker]

private theorem pair_pauli_representation (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R) (i j : Fin 3) :
    firstSlot V.conjTranspose * pairPauli i j * firstSlot V =
      ∑ k : Fin 3, (R i k : ℂ) • pairPauli k j := by
  rw [first_slot_conjugate_pair, hrep i]
  simp only [pairPauli, Fin.sum_univ_three, Matrix.add_kronecker,
    Matrix.smul_kronecker]

private theorem first_spin_prepared_first_trace (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (ρ : PairOperator) (i : Fin 3) :
    Matrix.trace (firstSpinPrepared V ρ * firstSlot (pauliAt i)) =
      ∑ j : Fin 3, (R i j : ℂ) •
        Matrix.trace (ρ * firstSlot (pauliAt j)) := by
  rw [first_spin_prepared_trace, first_slot_pauli_representation V R hrep i,
    Finset.mul_sum, Matrix.trace_sum]
  simp only [mul_smul_comm, Matrix.trace_smul]

private theorem first_spin_prepared_pair_trace (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (ρ : PairOperator) (i j : Fin 3) :
    Matrix.trace (firstSpinPrepared V ρ * pairPauli i j) =
      ∑ k : Fin 3, (R i k : ℂ) •
        Matrix.trace (ρ * pairPauli k j) := by
  rw [first_spin_prepared_trace, pair_pauli_representation V R hrep i j,
    Finset.mul_sum, Matrix.trace_sum]
  simp only [mul_smul_comm, Matrix.trace_smul]

theorem first_spin_prepared_first_bloch (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (ρ : PairOperator) :
    firstBlochOf (firstSpinPrepared V ρ) =
      R.mulVec (firstBlochOf ρ) := by
  funext i
  rw [firstBlochOf, first_spin_prepared_first_trace V R hrep ρ i]
  simp [Matrix.mulVec, dotProduct, firstBlochOf, Complex.mul_re,
    Fin.sum_univ_three]

theorem first_spin_prepared_second_bloch (V : SpinOperator)
    (hunit : V.conjTranspose * V = 1) (ρ : PairOperator) :
    secondBlochOf (firstSpinPrepared V ρ) = secondBlochOf ρ := by
  funext j
  simp only [secondBlochOf, first_spin_prepared_trace,
    first_slot_conjugate_second V hunit j]

theorem first_spin_prepared_correlation_bloch (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (ρ : PairOperator) :
    correlationBlochOf (firstSpinPrepared V ρ) =
      R * correlationBlochOf ρ := by
  ext i j
  rw [correlationBlochOf, first_spin_prepared_pair_trace V R hrep ρ i j]
  simp [Matrix.mul_apply, correlationBlochOf, Complex.mul_re,
    Fin.sum_univ_three]

private theorem first_slot_conjTranspose (V : SpinOperator) :
    (firstSlot V).conjTranspose = firstSlot V.conjTranspose := by
  simp [firstSlot, Matrix.conjTranspose_kronecker]

theorem first_spin_prepared_posSemidef (V : SpinOperator)
    (ρ : PairOperator) (hρ : ρ.PosSemidef) :
    (firstSpinPrepared V ρ).PosSemidef := by
  rw [firstSpinPrepared, ← first_slot_conjTranspose]
  exact hρ.mul_mul_conjTranspose_same (firstSlot V)

theorem first_spin_prepared_trace_one (V : SpinOperator)
    (hunit : V.conjTranspose * V = 1)
    (ρ : PairOperator) (htr : Matrix.trace ρ = 1) :
    Matrix.trace (firstSpinPrepared V ρ) = 1 := by
  have hslot : firstSlot V.conjTranspose * firstSlot V = 1 := by
    simp [firstSlot, ← Matrix.mul_kronecker_mul, hunit]
  unfold firstSpinPrepared
  calc
    Matrix.trace (firstSlot V * ρ * firstSlot V.conjTranspose) =
        Matrix.trace (firstSlot V.conjTranspose *
          (firstSlot V * ρ)) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ρ := by rw [← Matrix.mul_assoc, hslot, Matrix.one_mul]
    _ = 1 := htr

/-- The manuscript's Bloch coefficient law follows from the
specified Pauli action of a supplied first-spin unitary. -/
theorem first_spin_prepared_density (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (hunit : V.conjTranspose * V = 1)
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) :
    firstSpinPrepared V ρ =
      blochDensity (R.mulVec (firstBlochOf ρ))
        (secondBlochOf ρ) (R * correlationBlochOf ρ) := by
  have hp := first_spin_prepared_posSemidef V ρ hρ
  have ht := first_spin_prepared_trace_one V hunit ρ htr
  rw [← hermitian_trace_one_bloch_expansion _ hp.isHermitian ht]
  rw [first_spin_prepared_first_bloch V R hrep,
    first_spin_prepared_second_bloch V hunit,
    first_spin_prepared_correlation_bloch V R hrep]

/-- A Pauli-represented first-spin unitary produces exactly the
prepared vector history used by the four-setting proof package. -/
theorem first_spin_unitary_prepared_history (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (hunit : V.conjTranspose * V = 1)
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (i : Fin 3) (phase : ℝ) :
    Matrix.trace (firstSpinPrepared V ρ *
      ((swapEvolution (phase / 2)).conjTranspose *
        firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
      (preparedHistory R (firstBlochOf ρ) (secondBlochOf ρ)
        (correlationBlochOf ρ) phase i : ℂ) := by
  rw [physical_state_evolved_trace_free_history _
    (first_spin_prepared_posSemidef V ρ hρ)
    (first_spin_prepared_trace_one V hunit ρ htr)]
  rw [first_spin_prepared_first_bloch V R hrep,
    first_spin_prepared_second_bloch V hunit,
    first_spin_prepared_correlation_bloch V R hrep]
  rfl

/-- The three real first-spin means actually recorded after a
first-spin unitary and exchange evolution. -/
noncomputable def physicalPreparedHistory (V : SpinOperator)
    (ρ : PairOperator) (phase : ℝ) : Bloch3 :=
  fun i => (Matrix.trace (firstSpinPrepared V ρ *
    ((swapEvolution (phase / 2)).conjTranspose *
      firstSlot (pauliAt i) * swapEvolution (phase / 2)))).re

theorem physical_prepared_history_eq (V : SpinOperator)
    (R : Correlation3) (hrep : PauliRepresents V R)
    (hunit : V.conjTranspose * V = 1)
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) (phase : ℝ) :
    physicalPreparedHistory V ρ phase =
      preparedHistory R (firstBlochOf ρ) (secondBlochOf ρ)
        (correlationBlochOf ρ) phase := by
  funext i
  have h := first_spin_unitary_prepared_history V R hrep hunit
    ρ hρ htr i phase
  exact congrArg Complex.re h

theorem physical_history_equal_of_prepared_history_equal
    (V : SpinOperator) (R : Correlation3)
    (hrep : PauliRepresents V R)
    (hunit : V.conjTranspose * V = 1)
    (ρ₀ ρ₁ : PairOperator)
    (hρ₀ : ρ₀.PosSemidef) (hρ₁ : ρ₁.PosSemidef)
    (htr₀ : Matrix.trace ρ₀ = 1)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (phase : ℝ)
    (h : preparedHistory R (firstBlochOf ρ₀)
      (secondBlochOf ρ₀) (correlationBlochOf ρ₀) phase =
      preparedHistory R (firstBlochOf ρ₁)
        (secondBlochOf ρ₁) (correlationBlochOf ρ₁) phase) :
    physicalPreparedHistory V ρ₀ phase =
      physicalPreparedHistory V ρ₁ phase := by
  rw [physical_prepared_history_eq V R hrep hunit ρ₀ hρ₀ htr₀,
    physical_prepared_history_eq V R hrep hunit ρ₁ hρ₁ htr₁]
  exact h

/-- The universal three-setting obstruction also applies to the
actual unitary gates and matrix-trace measurements of the source
model, when each gate is represented by a proper Bloch rotation. -/
theorem three_unitary_preparations_noninjective_physical
    (V : Fin 3 → SpinOperator) (R : Fin 3 → Correlation3)
    (hrep : ∀ j, PauliRepresents (V j) (R j))
    (hunit : ∀ j, (V j).conjTranspose * V j = 1)
    (horth : ∀ j, (R j).transpose * R j = 1)
    (hdet : ∀ j, (R j).det = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      ∀ j phase,
        physicalPreparedHistory (V j) ρ₀ phase =
          physicalPreparedHistory (V j) ρ₁ phase := by
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, h₀, h₁, h₂⟩ :=
    three_preparations_noninjective_physical
      (R 0) (R 1) (R 2)
      (horth 0) (horth 1) (horth 2)
      (hdet 0) (hdet 1) (hdet 2)
  refine ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, ?_⟩
  intro j phase
  fin_cases j
  · exact physical_history_equal_of_prepared_history_equal
      (V 0) (R 0) (hrep 0) (hunit 0)
      ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁ phase (h₀ phase)
  · exact physical_history_equal_of_prepared_history_equal
      (V 1) (R 1) (hrep 1) (hunit 1)
      ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁ phase (h₁ phase)
  · exact physical_history_equal_of_prepared_history_equal
      (V 2) (R 2) (hrep 2) (hunit 2)
      ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁ phase (h₂ phase)

theorem two_unitary_preparations_noninjective_physical
    (V₀ V₁ : SpinOperator) (R₀ R₁ : Correlation3)
    (hrep₀ : PauliRepresents V₀ R₀)
    (hrep₁ : PauliRepresents V₁ R₁)
    (hunit₀ : V₀.conjTranspose * V₀ = 1)
    (hunit₁ : V₁.conjTranspose * V₁ = 1)
    (horth₀ : R₀.transpose * R₀ = 1)
    (horth₁ : R₁.transpose * R₁ = 1)
    (hdet₀ : R₀.det = 1) (hdet₁ : R₁.det = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase, physicalPreparedHistory V₀ ρ₀ phase =
        physicalPreparedHistory V₀ ρ₁ phase) ∧
      (∀ phase, physicalPreparedHistory V₁ ρ₀ phase =
        physicalPreparedHistory V₁ ρ₁ phase) := by
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, h₀, h₁⟩ :=
    two_preparations_noninjective_physical R₀ R₁
      horth₀ horth₁ hdet₀ hdet₁
  refine ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, ?_, ?_⟩
  · intro phase
    exact physical_history_equal_of_prepared_history_equal
      V₀ R₀ hrep₀ hunit₀ ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁
      phase (h₀ phase)
  · intro phase
    exact physical_history_equal_of_prepared_history_equal
      V₁ R₁ hrep₁ hunit₁ ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁
      phase (h₁ phase)

theorem one_unitary_preparation_noninjective_physical
    (V : SpinOperator) (R : Correlation3)
    (hrep : PauliRepresents V R)
    (hunit : V.conjTranspose * V = 1)
    (horth : R.transpose * R = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      ∀ phase, physicalPreparedHistory V ρ₀ phase =
        physicalPreparedHistory V ρ₁ phase := by
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, h⟩ :=
    one_preparation_noninjective_physical R
      ((mul_eq_one_comm).mpr horth)
  refine ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, ?_⟩
  intro phase
  exact physical_history_equal_of_prepared_history_equal
    V R hrep hunit ρ₀ ρ₁ hp₀ hp₁ ht₀ ht₁ phase (h phase)

theorem zero_unitary_preparations_noninjective_physical :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ :=
  zero_preparations_noninjective_physical

/-- Any three independent nondegenerate represented first-spin
unitaries, together with the identity gate, separate arbitrary
physical two-spin states by their actual matrix-trace histories. -/
theorem four_represented_unitary_histories_injective
    (axes : Fin 3 → Bloch3) (angles : Fin 3 → ℝ)
    (haxes : ∀ j, squaredLength3 (axes j) = 1)
    (hsin : ∀ j, Real.sin (angles j) ≠ 0)
    (hind : LinearIndependent ℝ axes)
    (V : Fin 3 → SpinOperator)
    (hrep : ∀ j, PauliRepresents (V j)
      (rotationAbout (angles j) (axes j)))
    (hunit : ∀ j, (V j).conjTranspose * V j = 1)
    (ρ₀ ρ₁ : PairOperator)
    (hρ₀ : ρ₀.PosSemidef) (hρ₁ : ρ₁.PosSemidef)
    (htr₀ : Matrix.trace ρ₀ = 1)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (hidentity : ∀ phase,
      physicalPreparedHistory 1 ρ₀ phase =
        physicalPreparedHistory 1 ρ₁ phase)
    (hrotated : ∀ j phase,
      physicalPreparedHistory (V j) ρ₀ phase =
        physicalPreparedHistory (V j) ρ₁ phase) :
    ρ₀ = ρ₁ := by
  have hidenRep : PauliRepresents (1 : SpinOperator)
      (1 : Correlation3) := by
    intro i
    simp [Matrix.one_apply]
  apply four_prepared_physical_states_injective axes angles
    haxes hsin hind ρ₀ ρ₁ hρ₀ hρ₁ htr₀ htr₁
  · intro phase
    simpa only [physical_prepared_history_eq 1 1 hidenRep
      (by simp) ρ₀ hρ₀ htr₀ phase,
      physical_prepared_history_eq 1 1 hidenRep
      (by simp) ρ₁ hρ₁ htr₁ phase]
      using hidentity phase
  · intro j phase
    simpa only [physical_prepared_history_eq (V j)
      (rotationAbout (angles j) (axes j))
      (hrep j) (hunit j) ρ₀ hρ₀ htr₀ phase,
      physical_prepared_history_eq (V j)
      (rotationAbout (angles j) (axes j))
      (hrep j) (hunit j) ρ₁ hρ₁ htr₁ phase]
      using hrotated j phase

end Continuance.SpinReadout
