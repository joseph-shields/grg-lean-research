import Continuance.SpinReadout.FreeClass
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# PUB05 Proposition 3.1: exact Pauli and swap algebra

The four-dimensional operators use the computational two-spin basis.
This module checks the source's Hamiltonian identity and swap
involution before the time-dependent readout calculation.
-/

namespace Continuance.SpinReadout

open scoped Kronecker

abbrev SpinIndex := Fin 2
abbrev PairIndex := SpinIndex × SpinIndex
abbrev SpinOperator := Matrix SpinIndex SpinIndex ℂ
abbrev PairOperator := Matrix PairIndex PairIndex ℂ

def pauliX : SpinOperator := ![![0, 1], ![1, 0]]
def pauliY : SpinOperator := ![![0, -Complex.I], ![Complex.I, 0]]
def pauliZ : SpinOperator := ![![1, 0], ![0, -1]]

def slotSwap : PairOperator :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- The swap operator is an involution on both spin slots. -/
theorem slot_swap_square : slotSwap * slotSwap = 1 := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [slotSwap, Matrix.mul_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type, Matrix.one_apply]

/-- The exact two-spin identity behind the manuscript's exchange
Hamiltonian: Σ_i σ_i⊗σ_i = 2S-I. -/
theorem pauli_tensor_sum_eq_swap :
    pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY +
      pauliZ ⊗ₖ pauliZ =
        (2 : ℂ) • slotSwap - 1 := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [pauliX, pauliY, pauliZ, slotSwap,
      Matrix.kroneckerMap,
      Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Complex.I_mul_I]

/-- The exchange Hamiltonian in the Pauli convention used in PUB05. -/
noncomputable def exchangeHamiltonian (A : ℝ) : PairOperator :=
  ((A : ℂ) / 4) •
    (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)

/-- The source's exchange Hamiltonian is a scalar shift of swap. -/
theorem exchange_hamiltonian_eq_swap (A : ℝ) :
    exchangeHamiltonian A = ((A : ℂ) / 2) • slotSwap - ((A : ℂ) / 4) • 1 := by
  rw [exchangeHamiltonian, pauli_tensor_sum_eq_swap]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply]
  ring

/-- Swapping two slots is Hermitian. -/
theorem slot_swap_conjTranspose : slotSwap.conjTranspose = slotSwap := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [slotSwap, Matrix.conjTranspose_apply]

/-- The manuscript's partial-swap evolution, with its global phase removed. -/
noncomputable def swapEvolution (θ : ℝ) : PairOperator :=
  (Real.cos θ : ℂ) • 1 - ((Real.sin θ : ℂ) * Complex.I) • slotSwap

/-- The adjoint reverses the sign of the imaginary swap term. -/
theorem swap_evolution_adjoint (θ : ℝ) :
    (swapEvolution θ).conjTranspose =
      (Real.cos θ : ℂ) • 1 + ((Real.sin θ : ℂ) * Complex.I) • slotSwap := by
  simp [swapEvolution, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, slot_swap_conjTranspose,
    ← Complex.cos_conj, ← Complex.sin_conj]

/-- The partial swap preserves the norm of every two-spin state. -/
theorem swap_evolution_unitary (θ : ℝ) :
    (swapEvolution θ).conjTranspose * swapEvolution θ = 1 := by
  rw [swap_evolution_adjoint, swapEvolution]
  simp only [add_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, slot_swap_square]
  have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hs : ((Real.sin θ : ℂ) * Complex.I) *
      ((Real.sin θ : ℂ) * Complex.I) = -((Real.sin θ : ℂ) ^ 2) := by
    calc
      _ = ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) *
          (Complex.I * Complex.I) := by ring
      _ = -((Real.sin θ : ℂ) ^ 2) := by
        rw [Complex.I_mul_I]
        ring
  calc
    _ = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) •
        (1 : PairOperator) := by
      simp only [smul_add, smul_smul, hs]
      module
    _ = 1 := by rw [htrig]; simp

/-- A one-spin observable acting on the measured (first) slot. -/
def firstSlot (M : SpinOperator) : PairOperator := M ⊗ₖ 1

/-- The same observable acting on the unmeasured (second) slot. -/
def secondSlot (M : SpinOperator) : PairOperator := 1 ⊗ₖ M

/-- Swap moves every first-slot observable to the second slot. -/
theorem swap_conjugates_first_slot (M : SpinOperator) :
    slotSwap * firstSlot M * slotSwap = secondSlot M := by
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    fin_cases j₁ <;> fin_cases j₂ <;>
    simp [slotSwap, firstSlot, secondSlot, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap,
      Matrix.one_apply]

/-- A single entry of swap followed by a first-slot observable. -/
theorem swap_mul_first_slot_apply (M : SpinOperator) (p q : PairIndex) :
    (slotSwap * firstSlot M) p q =
      if p.1 = q.2 then M p.2 q.1 else 0 := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    fin_cases q₁ <;> fin_cases q₂ <;>
    simp [slotSwap, firstSlot, Matrix.mul_apply,
      Fintype.sum_prod_type,
      Matrix.kroneckerMap, Matrix.one_apply]

/-- A single entry of a first-slot observable followed by swap. -/
theorem first_slot_mul_swap_apply (M : SpinOperator) (p q : PairIndex) :
    (firstSlot M * slotSwap) p q =
      if p.2 = q.1 then M p.1 q.2 else 0 := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;>
    fin_cases q₁ <;> fin_cases q₂ <;>
    simp [slotSwap, firstSlot, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap, Matrix.one_apply]

/-- Expansion of the Heisenberg-evolved first-slot observable. The
remaining readout step is its trace against the Bloch-form density. -/
theorem evolved_first_slot (M : SpinOperator) (θ : ℝ) :
    (swapEvolution θ).conjTranspose * firstSlot M * swapEvolution θ =
      ((Real.cos θ : ℂ) ^ 2) • firstSlot M +
      ((Real.sin θ : ℂ) ^ 2) • secondSlot M +
      (((Real.cos θ : ℂ) * (Real.sin θ : ℂ)) * Complex.I) •
        (slotSwap * firstSlot M - firstSlot M * slotSwap) := by
  rw [swap_evolution_adjoint, swapEvolution]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, swap_conjugates_first_slot]
  have hs : ((Real.sin θ : ℂ) * Complex.I) *
      ((Real.sin θ : ℂ) * Complex.I) = -((Real.sin θ : ℂ) ^ 2) := by
    calc
      _ = ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) *
          (Complex.I * Complex.I) := by ring
      _ = -((Real.sin θ : ℂ) ^ 2) := by
        rw [Complex.I_mul_I]
        ring
  simp only [smul_add, smul_sub, smul_smul, hs]
  module

end Continuance.SpinReadout
