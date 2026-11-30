import Continuance.SpinReadout.PositiveWitness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# PUB05 Proposition 3.1: completeness of the Pauli-product expansion

The trace calculation is stated for Bloch-form matrices. This module
reconstructs arbitrary two-spin operators from Pauli-product trace
coefficients, then specializes to physical Hermitian matrices.
-/

namespace Continuance.SpinReadout

open scoped Kronecker
open scoped ComplexOrder

private theorem trace_mul_pauliX (M : SpinOperator) :
    Matrix.trace (M * pauliX) = M 0 1 + M 1 0 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [pauliX]

private theorem trace_mul_pauliY (M : SpinOperator) :
    Matrix.trace (M * pauliY) =
      Complex.I * M 0 1 - Complex.I * M 1 0 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [pauliY]
  ring

private theorem trace_mul_pauliZ (M : SpinOperator) :
    Matrix.trace (M * pauliZ) = M 0 0 - M 1 1 := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [pauliZ]
  ring

/-- The identity and three Pauli matrices span every complex
two-by-two matrix, with coefficients fixed by trace pairings. -/
theorem spin_pauli_reconstruction (M : SpinOperator) :
    ((Matrix.trace M) / 2) • (1 : SpinOperator) +
      ∑ i : Fin 3,
        ((Matrix.trace (M * pauliAt i)) / 2) • pauliAt i = M := by
  simp only [Fin.sum_univ_three]
  change ((Matrix.trace M) / 2) • (1 : SpinOperator) +
    (((Matrix.trace (M * pauliX)) / 2) • pauliX +
      ((Matrix.trace (M * pauliY)) / 2) • pauliY +
      ((Matrix.trace (M * pauliZ)) / 2) • pauliZ) = M
  rw [trace_mul_pauliX, trace_mul_pauliY,
    trace_mul_pauliZ, Matrix.trace_fin_two]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.add_apply, Matrix.smul_apply] <;>
    simp [pauliX, pauliY, pauliZ] <;>
    ring_nf <;>
    simp [show Complex.I ^ 2 = (-1 : ℂ) by
      simp [pow_two, Complex.I_mul_I]] <;>
    ring

/-- `none` is the identity; the three other labels are the Pauli axes. -/
def spinBasis : Option (Fin 3) → SpinOperator
  | none => 1
  | some i => pauliAt i

abbrev PauliPairLabel := Option (Fin 3) × Option (Fin 3)

def pairBasis (p : PauliPairLabel) : PairOperator :=
  spinBasis p.1 ⊗ₖ spinBasis p.2

theorem spin_basis_trace_pair (i j : Option (Fin 3)) :
    Matrix.trace (spinBasis i * spinBasis j) =
      if i = j then (2 : ℂ) else 0 := by
  cases i with
  | none =>
      cases j with
      | none => simp [spinBasis, Matrix.trace_one]
      | some j => simp [spinBasis, pauli_trace_zero]
  | some i =>
      cases j with
      | none => simp [spinBasis, pauli_trace_zero]
      | some j => simpa [spinBasis] using pauli_trace_pair i j

theorem pair_basis_trace_pair (p q : PauliPairLabel) :
    Matrix.trace (pairBasis p * pairBasis q) =
      if p = q then (4 : ℂ) else 0 := by
  rw [pairBasis, pairBasis, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, spin_basis_trace_pair,
    spin_basis_trace_pair]
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all
  norm_num

theorem pair_basis_linearIndependent :
    LinearIndependent ℂ pairBasis := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc p
  have ht := congrArg
    (fun M : PairOperator => Matrix.trace (M * pairBasis p)) hc
  simp only [Finset.sum_mul, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul,
    pair_basis_trace_pair] at ht
  simp at ht
  exact ht

theorem pair_basis_card_eq_finrank :
    Fintype.card PauliPairLabel = Module.finrank ℂ PairOperator := by
  simp [PauliPairLabel, PairOperator, PairIndex, SpinIndex,
    Module.finrank_matrix]

noncomputable def pauliPairBasis : Module.Basis PauliPairLabel ℂ PairOperator :=
  basisOfLinearIndependentOfCardEqFinrank'
    pairBasis pair_basis_linearIndependent pair_basis_card_eq_finrank

theorem pauli_pair_basis_apply (p : PauliPairLabel) :
    pauliPairBasis p = pairBasis p := by
  simp [pauliPairBasis]

theorem pauli_pair_basis_coordinate (M : PairOperator)
    (p : PauliPairLabel) :
    pauliPairBasis.repr M p = Matrix.trace (M * pairBasis p) / 4 := by
  have h := congrArg
    (fun N : PairOperator => Matrix.trace (N * pairBasis p))
    (pauliPairBasis.sum_repr M)
  simp only [Finset.sum_mul, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul,
    pauli_pair_basis_apply, pair_basis_trace_pair] at h
  simp at h
  calc
    pauliPairBasis.repr M p =
        (4 * pauliPairBasis.repr M p) / 4 := by ring
    _ = Matrix.trace (M * pairBasis p) / 4 := by
      rw [mul_comm (4 : ℂ), h]

/-- The sixteen trace coefficients reconstruct every complex
two-spin operator; no Hermiticity hypothesis is needed here. -/
theorem pair_pauli_reconstruction (M : PairOperator) :
    (∑ p : PauliPairLabel,
      (Matrix.trace (M * pairBasis p) / 4) • pairBasis p) = M := by
  calc
    _ = ∑ p : PauliPairLabel,
        (pauliPairBasis.repr M p) • pauliPairBasis p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [pauli_pair_basis_apply, pauli_pair_basis_coordinate]
    _ = M := pauliPairBasis.sum_repr M

theorem pair_basis_trace_injective (M N : PairOperator)
    (h : ∀ p : PauliPairLabel,
      Matrix.trace (M * pairBasis p) =
        Matrix.trace (N * pairBasis p)) : M = N := by
  rw [← pair_pauli_reconstruction M,
    ← pair_pauli_reconstruction N]
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p]

/-- The trace of a product of two Hermitian operators is real,
even though their product need not itself be Hermitian. -/
theorem trace_mul_hermitian_ofReal
    (M B : PairOperator) (hM : M.IsHermitian)
    (hB : B.IsHermitian) :
    ((Matrix.trace (M * B)).re : ℂ) =
      Matrix.trace (M * B) := by
  apply Complex.conj_eq_iff_re.mp
  change star (Matrix.trace (M * B)) = Matrix.trace (M * B)
  rw [← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, hM.eq, hB.eq,
    Matrix.trace_mul_comm]

noncomputable def firstBlochOf (M : PairOperator) : Bloch3 :=
  fun i => (Matrix.trace (M * firstSlot (pauliAt i))).re

noncomputable def secondBlochOf (M : PairOperator) : Bloch3 :=
  fun i => (Matrix.trace (M * secondSlot (pauliAt i))).re

noncomputable def correlationBlochOf (M : PairOperator) : Correlation3 :=
  fun i j => (Matrix.trace (M * pairPauli i j)).re

/-- Every Hermitian unit-trace four-by-four operator has the real
Bloch expansion printed in PUB05, with coefficients fixed by Pauli
expectations. Positivity is not needed for this linear-algebra fact. -/
theorem hermitian_trace_one_bloch_expansion
    (M : PairOperator) (hM : M.IsHermitian)
    (htr : Matrix.trace M = 1) :
    blochDensity (firstBlochOf M) (secondBlochOf M)
      (correlationBlochOf M) = M := by
  apply pair_basis_trace_injective
  intro p
  rcases p with ⟨u,v⟩
  cases u with
  | none =>
      cases v with
      | none =>
          simp [pairBasis, spinBasis,
            bloch_density_trace_one, htr]
      | some j =>
          change Matrix.trace
            (blochDensity (firstBlochOf M) (secondBlochOf M)
              (correlationBlochOf M) * secondSlot (pauliAt j)) =
            Matrix.trace (M * secondSlot (pauliAt j))
          rw [bloch_density_second_trace]
          exact trace_mul_hermitian_ofReal M _ hM
            (second_slot_pauli_isHermitian j)
  | some i =>
      cases v with
      | none =>
          change Matrix.trace
            (blochDensity (firstBlochOf M) (secondBlochOf M)
              (correlationBlochOf M) * firstSlot (pauliAt i)) =
            Matrix.trace (M * firstSlot (pauliAt i))
          rw [bloch_density_first_trace]
          exact trace_mul_hermitian_ofReal M _ hM
            (first_slot_pauli_isHermitian i)
      | some j =>
          change Matrix.trace
            (blochDensity (firstBlochOf M) (secondBlochOf M)
              (correlationBlochOf M) * pairPauli i j) =
            Matrix.trace (M * pairPauli i j)
          rw [bloch_density_pair_trace]
          exact trace_mul_hermitian_ofReal M _ hM
            (pair_pauli_isHermitian i j)

/-- The printed free-history formula applies to every positive
unit-trace two-spin state, without taking Bloch form as an axiom. -/
theorem physical_state_evolved_trace_free_history
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (i : Fin 3) (phase : ℝ) :
    Matrix.trace (ρ *
      ((swapEvolution (phase / 2)).conjTranspose *
        firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
      (freeHistory (firstBlochOf ρ) (secondBlochOf ρ)
        (correlationBlochOf ρ) phase i : ℂ) := by
  conv_lhs => rw [← hermitian_trace_one_bloch_expansion ρ hρ.isHermitian htr]
  exact bloch_density_evolved_trace_free_history _ _ _ i phase

/-- Two arbitrary physical states have equal entire first-spin
histories exactly when their two marginals and oriented correlation
records agree. -/
theorem physical_state_history_equal_iff
    (ρ₁ ρ₂ : PairOperator)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (htr₂ : Matrix.trace ρ₂ = 1) :
    (∀ phase : ℝ, ∀ i : Fin 3,
      Matrix.trace (ρ₁ *
        ((swapEvolution (phase / 2)).conjTranspose *
          firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
      Matrix.trace (ρ₂ *
        ((swapEvolution (phase / 2)).conjTranspose *
          firstSlot (pauliAt i) * swapEvolution (phase / 2)))) ↔
      firstBlochOf ρ₁ = firstBlochOf ρ₂ ∧
      secondBlochOf ρ₁ = secondBlochOf ρ₂ ∧
      orientedCorrelation (correlationBlochOf ρ₁) =
        orientedCorrelation (correlationBlochOf ρ₂) := by
  rw [← free_history_equal_iff]
  constructor
  · intro h phase
    funext i
    have hi := h phase i
    rw [physical_state_evolved_trace_free_history ρ₁ hρ₁ htr₁,
      physical_state_evolved_trace_free_history ρ₂ hρ₂ htr₂] at hi
    exact Complex.ofReal_injective hi
  · intro h phase i
    rw [physical_state_evolved_trace_free_history ρ₁ hρ₁ htr₁,
      physical_state_evolved_trace_free_history ρ₂ hρ₂ htr₂,
      h phase]

theorem physical_state_history_equal_iff_symmetric_difference
    (ρ₁ ρ₂ : PairOperator)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (htr₂ : Matrix.trace ρ₂ = 1) :
    (∀ phase : ℝ, ∀ i : Fin 3,
      Matrix.trace (ρ₁ *
        ((swapEvolution (phase / 2)).conjTranspose *
          firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
      Matrix.trace (ρ₂ *
        ((swapEvolution (phase / 2)).conjTranspose *
          firstSlot (pauliAt i) * swapEvolution (phase / 2)))) ↔
      firstBlochOf ρ₁ = firstBlochOf ρ₂ ∧
      secondBlochOf ρ₁ = secondBlochOf ρ₂ ∧
      (correlationBlochOf ρ₁ - correlationBlochOf ρ₂).transpose =
        correlationBlochOf ρ₁ - correlationBlochOf ρ₂ := by
  rw [physical_state_history_equal_iff ρ₁ ρ₂ hρ₁ hρ₂ htr₁ htr₂,
    oriented_correlation_equal_iff_symmetric_difference]

end Continuance.SpinReadout
