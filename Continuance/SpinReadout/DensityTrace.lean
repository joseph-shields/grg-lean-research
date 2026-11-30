import Continuance.SpinReadout.SwapHamiltonian
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# PUB05 Proposition 3.1: Pauli trace bridge

Trace identities that connect the checked four-dimensional operator
evolution to the Bloch-coordinate history. The density-matrix
positivity witness is a separate obligation.
-/

namespace Continuance.SpinReadout

open scoped Kronecker

def pauliAt : Fin 3 → SpinOperator := ![pauliX, pauliY, pauliZ]

def pairPauli (i j : Fin 3) : PairOperator := pauliAt i ⊗ₖ pauliAt j

/-- Each standard Pauli matrix is traceless. -/
theorem pauli_trace_zero (i : Fin 3) :
    Matrix.trace (pauliAt i) = 0 := by
  rw [Matrix.trace_fin_two]
  fin_cases i
  · change ((0 : ℂ) + 0) = 0
    ring
  · change ((0 : ℂ) + 0) = 0
    ring
  · change ((1 : ℂ) + (-1)) = 0
    ring

theorem first_slot_pauli_trace_zero (i : Fin 3) :
    Matrix.trace (firstSlot (pauliAt i)) = 0 := by
  rw [firstSlot, Matrix.trace_kronecker, pauli_trace_zero]
  simp

theorem second_slot_pauli_trace_zero (i : Fin 3) :
    Matrix.trace (secondSlot (pauliAt i)) = 0 := by
  rw [secondSlot, Matrix.trace_kronecker, pauli_trace_zero]
  simp

/-- The three Pauli matrices are orthogonal for the unnormalized
Hilbert-Schmidt trace pairing. -/
theorem pauli_trace_pair (i j : Fin 3) :
    Matrix.trace (pauliAt i * pauliAt j) =
      if i = j then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.trace_fin_two]
     simp only [Matrix.mul_apply, Fin.sum_univ_two])
  · change ((0 : ℂ) * 0 + 1 * 1) + (1 * 1 + 0 * 0) = 2
    ring
  · change ((0 : ℂ) * 0 + 1 * Complex.I) +
        (1 * (-Complex.I) + 0 * 0) = 0
    ring
  · change ((0 : ℂ) * 1 + 1 * 0) + (1 * 0 + 0 * (-1)) = 0
    ring
  · change ((0 : ℂ) * 0 + (-Complex.I) * 1) +
        (Complex.I * 1 + 0 * 0) = 0
    ring
  · change ((0 : ℂ) * 0 + (-Complex.I) * Complex.I) +
        (Complex.I * (-Complex.I) + 0 * 0) = 2
    rw [neg_mul, mul_neg, Complex.I_mul_I]
    ring
  · change ((0 : ℂ) * 1 + (-Complex.I) * 0) +
        (Complex.I * 0 + 0 * (-1)) = 0
    ring
  · change ((1 : ℂ) * 0 + 0 * 1) + (0 * 1 + (-1) * 0) = 0
    ring
  · change ((1 : ℂ) * 0 + 0 * Complex.I) +
        (0 * (-Complex.I) + (-1) * 0) = 0
    ring
  · change ((1 : ℂ) * 1 + 0 * 0) + (0 * 0 + (-1) * (-1)) = 2
    ring

/-- Tensor-product Pauli matrices inherit the product trace pairing. -/
theorem pair_pauli_trace_pair (i j k l : Fin 3) :
    Matrix.trace (pairPauli i j * pairPauli k l) =
      (if i = k then (2 : ℂ) else 0) *
        (if j = l then (2 : ℂ) else 0) := by
  rw [pairPauli, pairPauli, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, pauli_trace_pair, pauli_trace_pair]

/-- A two-spin correlation term has zero trace pairing with a
first-spin Pauli observable. -/
theorem pair_pauli_first_slot_trace_zero (i j k : Fin 3) :
    Matrix.trace (pairPauli i j * firstSlot (pauliAt k)) = 0 := by
  rw [pairPauli, firstSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.mul_one, pauli_trace_zero]
  simp

/-- The same orthogonality holds for a second-spin Pauli observable. -/
theorem pair_pauli_second_slot_trace_zero (i j k : Fin 3) :
    Matrix.trace (pairPauli i j * secondSlot (pauliAt k)) = 0 := by
  rw [pairPauli, secondSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.mul_one, pauli_trace_zero]
  simp

/-- First-slot Pauli observables have trace pairing four on the
matching axis and zero on the other axes. -/
theorem first_slot_trace_pair (i j : Fin 3) :
    Matrix.trace (firstSlot (pauliAt i) * firstSlot (pauliAt j)) =
      if i = j then (4 : ℂ) else 0 := by
  rw [firstSlot, firstSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.mul_one, pauli_trace_pair,
    Matrix.trace_one]
  split_ifs <;> norm_num

/-- The same normalization holds for the second slot. -/
theorem second_slot_trace_pair (i j : Fin 3) :
    Matrix.trace (secondSlot (pauliAt i) * secondSlot (pauliAt j)) =
      if i = j then (4 : ℂ) else 0 := by
  rw [secondSlot, secondSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.one_mul, pauli_trace_pair,
    Matrix.trace_one]
  split_ifs <;> norm_num

/-- Pauli observables on opposite slots are trace orthogonal. -/
theorem first_second_slot_trace_zero (i j : Fin 3) :
    Matrix.trace (firstSlot (pauliAt i) * secondSlot (pauliAt j)) = 0 := by
  rw [firstSlot, secondSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.mul_one, Matrix.one_mul,
    pauli_trace_zero]
  simp

theorem second_first_slot_trace_zero (i j : Fin 3) :
    Matrix.trace (secondSlot (pauliAt i) * firstSlot (pauliAt j)) = 0 := by
  rw [secondSlot, firstSlot, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.one_mul, Matrix.mul_one,
    pauli_trace_zero]
  simp

theorem pair_pauli_trace_zero (i j : Fin 3) :
    Matrix.trace (pairPauli i j) = 0 := by
  rw [pairPauli, Matrix.trace_kronecker, pauli_trace_zero]
  simp

theorem first_slot_pair_pauli_trace_zero (i j k : Fin 3) :
    Matrix.trace (firstSlot (pauliAt k) * pairPauli i j) = 0 := by
  rw [Matrix.trace_mul_comm]
  exact pair_pauli_first_slot_trace_zero i j k

theorem second_slot_pair_pauli_trace_zero (i j k : Fin 3) :
    Matrix.trace (secondSlot (pauliAt k) * pairPauli i j) = 0 := by
  rw [Matrix.trace_mul_comm]
  exact pair_pauli_second_slot_trace_zero i j k

/-- The commutator terms in the manuscript's oriented convention. -/
def orientedCommutator : Fin 3 → PairOperator :=
  ![pairPauli 2 1 - pairPauli 1 2,
    pairPauli 0 2 - pairPauli 2 0,
    pairPauli 1 0 - pairPauli 0 1]

private theorem pauliX_entry (r c : SpinIndex) :
    pauliX r c = if r = c then 0 else 1 := by
  fin_cases r <;> fin_cases c <;> rfl

private theorem pauliY_entry (r c : SpinIndex) :
    pauliY r c =
      if r = 0 ∧ c = 1 then -Complex.I
      else if r = 1 ∧ c = 0 then Complex.I else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

private theorem pauliZ_entry (r c : SpinIndex) :
    pauliZ r c = if r = c then if r = 0 then 1 else -1 else 0 := by
  fin_cases r <;> fin_cases c <;> rfl

/-- Each Pauli observable is Hermitian. -/
theorem pauli_isHermitian (i : Fin 3) : (pauliAt i).IsHermitian := by
  fin_cases i
  · change pauliX.IsHermitian
    apply Matrix.IsHermitian.ext
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [pauliX_entry]
  · change pauliY.IsHermitian
    apply Matrix.IsHermitian.ext
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [pauliY_entry]
  · change pauliZ.IsHermitian
    apply Matrix.IsHermitian.ext
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [pauliZ_entry]

theorem pauli_square (i : Fin 3) : pauliAt i * pauliAt i = 1 := by
  fin_cases i
  · change pauliX * pauliX = 1
    ext r c
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      norm_num [pauliX_entry, Matrix.one_apply]
  · change pauliY * pauliY = 1
    ext r c
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      norm_num [pauliY_entry, Matrix.one_apply, Complex.I_mul_I]
  · change pauliZ * pauliZ = 1
    ext r c
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;>
      norm_num [pauliZ_entry, Matrix.one_apply]

theorem pair_pauli_isHermitian (i j : Fin 3) :
    (pairPauli i j).IsHermitian := by
  change (pairPauli i j).conjTranspose = pairPauli i j
  rw [pairPauli, Matrix.conjTranspose_kronecker,
    (pauli_isHermitian i).eq, (pauli_isHermitian j).eq]

theorem pair_pauli_square (i j : Fin 3) :
    pairPauli i j * pairPauli i j = 1 := by
  rw [pairPauli, ← Matrix.mul_kronecker_mul,
    pauli_square, pauli_square, Matrix.one_kronecker_one]

theorem first_slot_pauli_isHermitian (i : Fin 3) :
    (firstSlot (pauliAt i)).IsHermitian := by
  change (firstSlot (pauliAt i)).conjTranspose = firstSlot (pauliAt i)
  rw [firstSlot, Matrix.conjTranspose_kronecker,
    (pauli_isHermitian i).eq, Matrix.conjTranspose_one]

theorem second_slot_pauli_isHermitian (i : Fin 3) :
    (secondSlot (pauliAt i)).IsHermitian := by
  change (secondSlot (pauliAt i)).conjTranspose = secondSlot (pauliAt i)
  rw [secondSlot, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, (pauli_isHermitian i).eq]

private theorem swap_commutator_x :
    Complex.I • (slotSwap * firstSlot pauliX - firstSlot pauliX * slotSwap) =
      pauliZ ⊗ₖ pauliY - pauliY ⊗ₖ pauliZ := by
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply,
    swap_mul_first_slot_apply, first_slot_mul_swap_apply,
    Matrix.kroneckerMap_apply, pauliX_entry, pauliY_entry,
    pauliZ_entry]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    fin_cases q₁ <;> fin_cases q₂ <;>
    norm_num [Complex.I_mul_I]

private theorem swap_commutator_y :
    Complex.I • (slotSwap * firstSlot pauliY - firstSlot pauliY * slotSwap) =
      pauliX ⊗ₖ pauliZ - pauliZ ⊗ₖ pauliX := by
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply,
    swap_mul_first_slot_apply, first_slot_mul_swap_apply,
    Matrix.kroneckerMap_apply, pauliX_entry, pauliY_entry,
    pauliZ_entry]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    fin_cases q₁ <;> fin_cases q₂ <;>
    norm_num [Complex.I_mul_I]

private theorem swap_commutator_z :
    Complex.I • (slotSwap * firstSlot pauliZ - firstSlot pauliZ * slotSwap) =
      pauliY ⊗ₖ pauliX - pauliX ⊗ₖ pauliY := by
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply,
    swap_mul_first_slot_apply, first_slot_mul_swap_apply,
    Matrix.kroneckerMap_apply, pauliX_entry, pauliY_entry,
    pauliZ_entry]
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    fin_cases q₁ <;> fin_cases q₂ <;>
    norm_num [Complex.I_mul_I] <;> ring

/-- The exact antisymmetric Pauli operator and sign in the source's
free-readout formula. -/
theorem swap_commutator_pauli (i : Fin 3) :
    Complex.I • (slotSwap * firstSlot (pauliAt i) -
      firstSlot (pauliAt i) * slotSwap) = orientedCommutator i := by
  fin_cases i
  · change Complex.I •
        (slotSwap * firstSlot pauliX - firstSlot pauliX * slotSwap) =
        pauliZ ⊗ₖ pauliY - pauliY ⊗ₖ pauliZ
    exact swap_commutator_x
  · change Complex.I •
        (slotSwap * firstSlot pauliY - firstSlot pauliY * slotSwap) =
        pauliX ⊗ₖ pauliZ - pauliZ ⊗ₖ pauliX
    exact swap_commutator_y
  · change Complex.I •
        (slotSwap * firstSlot pauliZ - firstSlot pauliZ * slotSwap) =
        pauliY ⊗ₖ pauliX - pauliX ⊗ₖ pauliY
    exact swap_commutator_z

/-- The first marginal part of the source's unscaled Bloch expansion. -/
noncomputable def firstBlochSum (a : Bloch3) : PairOperator :=
  ∑ i : Fin 3, ((a i : ℝ) : ℂ) • firstSlot (pauliAt i)

/-- Its trace pairing recovers exactly one first-spin coordinate. -/
theorem first_bloch_sum_trace (a : Bloch3) (k : Fin 3) :
    Matrix.trace (firstBlochSum a * firstSlot (pauliAt k)) =
      4 * (a k : ℂ) := by
  simp only [firstBlochSum, Finset.sum_mul, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul, first_slot_trace_pair]
  simp
  ring

theorem first_bloch_sum_trace_zero (a : Bloch3) :
    Matrix.trace (firstBlochSum a) = 0 := by
  simp [firstBlochSum, Matrix.trace_sum, Matrix.trace_smul,
    first_slot_pauli_trace_zero]

theorem first_bloch_sum_trace_second_zero (a : Bloch3) (k : Fin 3) :
    Matrix.trace (firstBlochSum a * secondSlot (pauliAt k)) = 0 := by
  simp [firstBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, first_second_slot_trace_zero]

theorem first_bloch_sum_trace_pair_zero
    (a : Bloch3) (k l : Fin 3) :
    Matrix.trace (firstBlochSum a * pairPauli k l) = 0 := by
  simp [firstBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, first_slot_pair_pauli_trace_zero]

/-- The second marginal and correlation parts of the same expansion. -/
noncomputable def secondBlochSum (b : Bloch3) : PairOperator :=
  ∑ i : Fin 3, ((b i : ℝ) : ℂ) • secondSlot (pauliAt i)

noncomputable def correlationBlochSum (T : Correlation3) : PairOperator :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((T i j : ℝ) : ℂ) • pairPauli i j

theorem first_bloch_sum_isHermitian (a : Bloch3) :
    (firstBlochSum a).IsHermitian := by
  change (firstBlochSum a).conjTranspose = firstBlochSum a
  simp [firstBlochSum, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, (first_slot_pauli_isHermitian _).eq]

theorem second_bloch_sum_isHermitian (b : Bloch3) :
    (secondBlochSum b).IsHermitian := by
  change (secondBlochSum b).conjTranspose = secondBlochSum b
  simp [secondBlochSum, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, (second_slot_pauli_isHermitian _).eq]

theorem correlation_bloch_sum_isHermitian (T : Correlation3) :
    (correlationBlochSum T).IsHermitian := by
  change (correlationBlochSum T).conjTranspose = correlationBlochSum T
  simp [correlationBlochSum, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, (pair_pauli_isHermitian _ _).eq]

theorem second_bloch_sum_trace_first_zero (b : Bloch3) (k : Fin 3) :
    Matrix.trace (secondBlochSum b * firstSlot (pauliAt k)) = 0 := by
  simp [secondBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, second_first_slot_trace_zero]

theorem second_bloch_sum_trace (b : Bloch3) (k : Fin 3) :
    Matrix.trace (secondBlochSum b * secondSlot (pauliAt k)) =
      4 * (b k : ℂ) := by
  simp only [secondBlochSum, Finset.sum_mul, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul, second_slot_trace_pair]
  simp
  ring

theorem second_bloch_sum_trace_zero (b : Bloch3) :
    Matrix.trace (secondBlochSum b) = 0 := by
  simp [secondBlochSum, Matrix.trace_sum, Matrix.trace_smul,
    second_slot_pauli_trace_zero]

theorem second_bloch_sum_trace_pair_zero
    (b : Bloch3) (k l : Fin 3) :
    Matrix.trace (secondBlochSum b * pairPauli k l) = 0 := by
  simp [secondBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, second_slot_pair_pauli_trace_zero]

theorem correlation_bloch_sum_trace_first_zero
    (T : Correlation3) (k : Fin 3) :
    Matrix.trace (correlationBlochSum T * firstSlot (pauliAt k)) = 0 := by
  simp [correlationBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, pair_pauli_first_slot_trace_zero]

theorem correlation_bloch_sum_trace_second_zero
    (T : Correlation3) (k : Fin 3) :
    Matrix.trace (correlationBlochSum T * secondSlot (pauliAt k)) = 0 := by
  simp [correlationBlochSum, Finset.sum_mul, Matrix.trace_sum,
    Matrix.trace_smul, pair_pauli_second_slot_trace_zero]

theorem correlation_bloch_sum_trace_pair
    (T : Correlation3) (k l : Fin 3) :
    Matrix.trace (correlationBlochSum T * pairPauli k l) =
      4 * (T k l : ℂ) := by
  simp only [correlationBlochSum, Finset.sum_mul, Matrix.trace_sum,
    smul_mul_assoc, Matrix.trace_smul, pair_pauli_trace_pair]
  simp
  ring

theorem correlation_bloch_sum_trace_zero (T : Correlation3) :
    Matrix.trace (correlationBlochSum T) = 0 := by
  simp [correlationBlochSum, Matrix.trace_sum, Matrix.trace_smul,
    pair_pauli_trace_zero]

/-- The source's $4\times4$ Bloch-form operator, with real
coefficients and the normalization factor one quarter. Positivity is
not assumed here; it is a separate physical-state condition. -/
noncomputable def blochDensity
    (a b : Bloch3) (T : Correlation3) : PairOperator :=
  ((1 : ℂ) / 4) •
    ((1 : PairOperator) + firstBlochSum a +
      secondBlochSum b + correlationBlochSum T)

/-- The Bloch-form matrix always has unit trace, independently of
the separate positivity condition. -/
theorem bloch_density_trace_one
    (a b : Bloch3) (T : Correlation3) :
    Matrix.trace (blochDensity a b T) = 1 := by
  simp [blochDensity, Matrix.trace_add, Matrix.trace_smul,
    first_bloch_sum_trace_zero, second_bloch_sum_trace_zero,
    correlation_bloch_sum_trace_zero, Matrix.trace_one,
    Fintype.card_prod]

/-- Real Bloch coefficients make the unit-trace matrix Hermitian. -/
theorem bloch_density_isHermitian
    (a b : Bloch3) (T : Correlation3) :
    (blochDensity a b T).IsHermitian := by
  unfold blochDensity
  have hbase : ((1 : PairOperator) + firstBlochSum a +
      secondBlochSum b + correlationBlochSum T).IsHermitian :=
    (((Matrix.isHermitian_one).add (first_bloch_sum_isHermitian a)).add
      (second_bloch_sum_isHermitian b)).add
      (correlation_bloch_sum_isHermitian T)
  exact hbase.smul (by simp [IsSelfAdjoint])

/-- Taking the first-slot Pauli expectation recovers the first
marginal coefficients of the Bloch-form operator. -/
theorem bloch_density_first_trace
    (a b : Bloch3) (T : Correlation3) (k : Fin 3) :
    Matrix.trace (blochDensity a b T * firstSlot (pauliAt k)) =
      (a k : ℂ) := by
  simp [blochDensity, add_mul, first_bloch_sum_trace,
    second_bloch_sum_trace_first_zero,
    correlation_bloch_sum_trace_first_zero,
    first_slot_pauli_trace_zero]

theorem bloch_density_second_trace
    (a b : Bloch3) (T : Correlation3) (k : Fin 3) :
    Matrix.trace (blochDensity a b T * secondSlot (pauliAt k)) =
      (b k : ℂ) := by
  simp [blochDensity, add_mul, first_bloch_sum_trace_second_zero,
    second_bloch_sum_trace, correlation_bloch_sum_trace_second_zero,
    second_slot_pauli_trace_zero]

theorem bloch_density_pair_trace
    (a b : Bloch3) (T : Correlation3) (k l : Fin 3) :
    Matrix.trace (blochDensity a b T * pairPauli k l) =
      (T k l : ℂ) := by
  simp [blochDensity, add_mul, first_bloch_sum_trace_pair_zero,
    second_bloch_sum_trace_pair_zero, correlation_bloch_sum_trace_pair,
    pair_pauli_trace_zero]

/-- The commutator expectation is twice the source's oriented
antisymmetric correlation record. -/
theorem bloch_density_oriented_commutator_trace
    (a b : Bloch3) (T : Correlation3) (i : Fin 3) :
    Matrix.trace (blochDensity a b T * orientedCommutator i) =
      2 * (orientedCorrelation T i : ℂ) := by
  fin_cases i <;>
    simp [orientedCommutator, orientedCorrelation, mul_sub,
      Matrix.trace_sub, bloch_density_pair_trace] <;>
    ring

/-- The actual complex-matrix trace of the evolved first-spin
observable, before converting the half-angle factors. -/
theorem bloch_density_evolved_trace_half_angle
    (a b : Bloch3) (T : Correlation3) (i : Fin 3) (θ : ℝ) :
    Matrix.trace (blochDensity a b T *
      ((swapEvolution θ).conjTranspose * firstSlot (pauliAt i) *
        swapEvolution θ)) =
      ((Real.cos θ : ℂ) ^ 2) * (a i : ℂ) +
      ((Real.sin θ : ℂ) ^ 2) * (b i : ℂ) +
      (2 * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ))) *
        (orientedCorrelation T i : ℂ) := by
  rw [evolved_first_slot]
  have hcomm :
      (((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) * Complex.I) •
          (slotSwap * firstSlot (pauliAt i) -
            firstSlot (pauliAt i) * slotSwap) =
        ((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) •
          orientedCommutator i := by
    rw [← smul_smul, swap_commutator_pauli]
  rw [hcomm]
  simp [mul_add, Matrix.trace_add, Matrix.trace_smul,
    bloch_density_first_trace, bloch_density_second_trace,
    bloch_density_oriented_commutator_trace]
  ring

/-- The complex-matrix expectation is precisely the real free-history
formula printed in PUB05 Proposition 3.1. -/
theorem bloch_density_evolved_trace_free_history
    (a b : Bloch3) (T : Correlation3) (i : Fin 3) (phase : ℝ) :
    Matrix.trace (blochDensity a b T *
      ((swapEvolution (phase / 2)).conjTranspose *
        firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
      (freeHistory a b T phase i : ℂ) := by
  rw [bloch_density_evolved_trace_half_angle]
  simp only [freeHistory]
  push_cast
  have hdouble : (2 : ℂ) * ((phase : ℂ) / 2) = (phase : ℂ) := by ring
  have hcos : Complex.cos ((phase : ℂ) / 2) ^ 2 =
      (1 + Complex.cos (phase : ℂ)) / 2 := by
    have h := Complex.cos_two_mul ((phase : ℂ) / 2)
    rw [hdouble] at h
    rw [h]
    ring
  have hsin : Complex.sin ((phase : ℂ) / 2) ^ 2 =
      (1 - Complex.cos (phase : ℂ)) / 2 := by
    have h := Complex.cos_two_mul_eq_one_sub ((phase : ℂ) / 2)
    rw [hdouble] at h
    rw [h]
    ring
  have hmix : (2 : ℂ) *
      (Complex.cos ((phase : ℂ) / 2) *
        Complex.sin ((phase : ℂ) / 2)) = Complex.sin (phase : ℂ) := by
    have h := Complex.sin_two_mul ((phase : ℂ) / 2)
    rw [hdouble] at h
    rw [h]
    ring
  rw [hcos, hsin, hmix]

end Continuance.SpinReadout
