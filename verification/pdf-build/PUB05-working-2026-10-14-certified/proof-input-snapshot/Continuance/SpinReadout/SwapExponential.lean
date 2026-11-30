import Continuance.SpinReadout.BlochCompleteness
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PUB05 Proposition 3.1: exchange Hamiltonian evolution

Diagonalize the four-dimensional slot swap, apply the matrix
exponential to the resulting diagonal Hamiltonian, and recover the
source's phase-stripped partial swap.
-/

namespace Continuance.SpinReadout

open scoped ComplexConjugate
open scoped ComplexOrder

private def swapPlusIndex : PairIndex := (0, 1)
private def swapMinusIndex : PairIndex := (1, 0)

private def swapChange : PairOperator := fun r c =>
  if r = c then
    if r = swapMinusIndex then -1 else 1
  else if (r = swapPlusIndex ∧ c = swapMinusIndex) ∨
      (r = swapMinusIndex ∧ c = swapPlusIndex) then 1 else 0

private noncomputable def swapChangeInverse : PairOperator := fun r c =>
  if r = c then
    if r = swapPlusIndex then 1 / 2
    else if r = swapMinusIndex then -1 / 2 else 1
  else if (r = swapPlusIndex ∧ c = swapMinusIndex) ∨
      (r = swapMinusIndex ∧ c = swapPlusIndex) then 1 / 2 else 0

private def swapEigenvalue (p : PairIndex) : ℂ :=
  if p = swapMinusIndex then -1 else 1

private theorem swap_change_mul_inverse :
    swapChange * swapChangeInverse = 1 := by
  ext r c
  rcases r with ⟨r₁,r₂⟩
  rcases c with ⟨c₁,c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;>
    fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [swapChange, swapChangeInverse,
      swapPlusIndex, swapMinusIndex,
      Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

private theorem swap_change_inverse_mul :
    swapChangeInverse * swapChange = 1 := by
  ext r c
  rcases r with ⟨r₁,r₂⟩
  rcases c with ⟨c₁,c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;>
    fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [swapChange, swapChangeInverse,
      swapPlusIndex, swapMinusIndex,
      Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]

private theorem swap_change_diagonal :
    swapChange * Matrix.diagonal swapEigenvalue *
      swapChangeInverse = slotSwap := by
  ext r c
  rcases r with ⟨r₁,r₂⟩
  rcases c with ⟨c₁,c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;>
    fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [swapChange, swapChangeInverse,
      swapEigenvalue, swapPlusIndex, swapMinusIndex,
      slotSwap, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply]

private theorem swap_change_isUnit : IsUnit swapChange :=
  isUnit_iff_exists_inv.mpr ⟨swapChangeInverse, swap_change_mul_inverse⟩

private theorem swap_change_inv : swapChange⁻¹ = swapChangeInverse :=
  Matrix.inv_eq_right_inv swap_change_mul_inverse

private theorem scaled_swap_diagonal (z : ℂ) :
    z • slotSwap = swapChange *
      Matrix.diagonal (fun p => z * swapEigenvalue p) *
      swapChangeInverse := by
  ext r c
  rcases r with ⟨r₁,r₂⟩
  rcases c with ⟨c₁,c₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;>
    fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [swapChange, swapChangeInverse,
      swapEigenvalue, swapPlusIndex, swapMinusIndex,
      slotSwap, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.smul_apply] <;>
    ring

/-- The exponential of a scalar multiple of the swap involution is
its hyperbolic even/odd decomposition. -/
theorem exp_scaled_swap (z : ℂ) :
    NormedSpace.exp (z • slotSwap) =
      (Complex.cosh z) • (1 : PairOperator) +
        (Complex.sinh z) • slotSwap := by
  have hdiag : NormedSpace.exp (z • slotSwap) =
      swapChange *
        Matrix.diagonal (fun p => Complex.exp (z * swapEigenvalue p)) *
          swapChangeInverse := by
    rw [scaled_swap_diagonal, ← swap_change_inv,
      Matrix.exp_conj swapChange _ swap_change_isUnit,
      Matrix.exp_diagonal, swap_change_inv]
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [hdiag]
  have hd : Matrix.diagonal
      (fun p => Complex.exp (z * swapEigenvalue p)) =
      (Complex.cosh z) • (1 : PairOperator) +
        (Complex.sinh z) • Matrix.diagonal swapEigenvalue := by
    ext p q
    by_cases hpq : p = q
    · subst q
      by_cases hp : p = swapMinusIndex
      · simp [Matrix.smul_apply, swapEigenvalue, hp,
          ← Complex.cosh_sub_sinh]
        ring
      · simp [Matrix.smul_apply, swapEigenvalue, hp,
          ← Complex.cosh_add_sinh]
    · simp [Matrix.smul_apply, hpq]
  rw [hd]
  calc
    swapChange *
        ((Complex.cosh z) • (1 : PairOperator) +
          (Complex.sinh z) • Matrix.diagonal swapEigenvalue) *
        swapChangeInverse =
      (Complex.cosh z) • (swapChange * swapChangeInverse) +
        (Complex.sinh z) •
          (swapChange * Matrix.diagonal swapEigenvalue *
            swapChangeInverse) := by
        simp only [mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc, mul_one]
    _ = _ := by rw [swap_change_mul_inverse,
      swap_change_diagonal]

/-- The phase-stripped partial swap is the exponential of the
imaginary swap generator at half the physical exchange phase. -/
theorem swap_evolution_eq_exp (θ : ℝ) :
    NormedSpace.exp (((-(θ : ℂ)) * Complex.I) • slotSwap) =
      swapEvolution θ := by
  rw [exp_scaled_swap]
  rw [Complex.cosh_mul_I, Complex.sinh_mul_I]
  simp [swapEvolution, Complex.cos_neg, Complex.sin_neg,
    sub_eq_add_neg]

theorem exp_scalar_identity (a : ℂ) :
    NormedSpace.exp (a • (1 : PairOperator)) =
      (Complex.exp a) • (1 : PairOperator) := by
  rw [Matrix.smul_one_eq_diagonal,
    Matrix.exp_diagonal, Pi.exp_def]
  simp only [Complex.exp_eq_exp_ℂ]
  rw [Matrix.smul_one_eq_diagonal]

private theorem scalar_identity_commutes_swap (a b : ℂ) :
    Commute (a • (1 : PairOperator)) (b • slotSwap) := by
  change (a • (1 : PairOperator)) * (b • slotSwap) =
    (b • slotSwap) * (a • (1 : PairOperator))
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul]
  rw [mul_comm a b]

/-- A scalar shift of the swap generator changes only the global
phase of its matrix exponential. -/
theorem exp_shifted_swap (a b : ℂ) :
    NormedSpace.exp (a • (1 : PairOperator) + b • slotSwap) =
      (Complex.exp a) •
        ((Complex.cosh b) • (1 : PairOperator) +
          (Complex.sinh b) • slotSwap) := by
  rw [Matrix.exp_add_of_commute _ _
    (scalar_identity_commutes_swap a b),
    exp_scalar_identity, exp_scaled_swap]
  simp only [smul_mul_assoc, one_mul]

/-- In time units with `s = t/ℏ`, the source exchange Hamiltonian
generates the partial swap with its exact scalar phase. -/
theorem exchange_hamiltonian_exponential (A s : ℝ) :
    NormedSpace.exp
        (((-(s : ℂ)) * Complex.I) • exchangeHamiltonian A) =
      (Complex.exp (((((A * s : ℝ) : ℂ) / 4) * Complex.I))) •
        swapEvolution (A * s / 2) := by
  let a : ℂ := ((((A * s : ℝ) : ℂ) / 4) * Complex.I)
  let b : ℂ := (-(((A * s / 2 : ℝ) : ℂ))) * Complex.I
  have hb : b = (-(((A * s / 2 : ℝ) : ℂ))) * Complex.I := rfl
  have harg : (((-(s : ℂ)) * Complex.I) • exchangeHamiltonian A) =
      a • (1 : PairOperator) + b • slotSwap := by
    rw [exchange_hamiltonian_eq_swap]
    simp only [smul_sub, smul_smul]
    have hswap : ((-(s : ℂ)) * Complex.I) * ((A : ℂ) / 2) = b := by
      dsimp [b]
      push_cast
      ring
    have hid : -(((-(s : ℂ)) * Complex.I) * ((A : ℂ) / 4)) = a := by
      dsimp [a]
      push_cast
      ring
    rw [← hswap, ← hid]
    module
  rw [harg, Matrix.exp_add_of_commute _ _
    (scalar_identity_commutes_swap a b),
    exp_scalar_identity]
  have hs : NormedSpace.exp (b • slotSwap) =
      swapEvolution (A * s / 2) := by
    rw [hb]
    exact swap_evolution_eq_exp _
  rw [hs]
  simp only [smul_mul_assoc, one_mul]
  rfl

/-- The manuscript's dimensionless phase is `τ = A t / ℏ`.
The identity is algebraic for any real `ℏ`; physical use takes `ℏ > 0`. -/
theorem exchange_hamiltonian_exponential_physical
    (A t ℏ : ℝ) :
    NormedSpace.exp
        (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
          exchangeHamiltonian A) =
      (Complex.exp (((((A * t / ℏ : ℝ) : ℂ) / 4) * Complex.I))) •
        swapEvolution ((A * t / ℏ) / 2) := by
  simpa only [show A * (t / ℏ) = A * t / ℏ by ring] using
    exchange_hamiltonian_exponential A (t / ℏ)

private theorem exponential_imaginary_modulus_one (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) *
      Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  change conj (Complex.exp ((x : ℂ) * Complex.I)) *
    Complex.exp ((x : ℂ) * Complex.I) = 1
  rw [← Complex.exp_conj]
  have hc : conj ((x : ℂ) * Complex.I) =
      -((x : ℂ) * Complex.I) := by simp
  rw [hc, ← Complex.exp_add]
  simp

/-- A scalar complex phase disappears from every Heisenberg
observable, so the phase-stripped partial swap has the same readout. -/
theorem imaginary_global_phase_cancels
    (x : ℝ) (U O : PairOperator) :
    ((Complex.exp ((x : ℂ) * Complex.I) • U).conjTranspose *
      O * (Complex.exp ((x : ℂ) * Complex.I) • U)) =
        U.conjTranspose * O * U := by
  rw [Matrix.conjTranspose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (Complex.exp ((x : ℂ) * Complex.I))
    (star (Complex.exp ((x : ℂ) * Complex.I)))]
  rw [exponential_imaginary_modulus_one]
  simp

/-- Global phase cancellation identifies every Heisenberg matrix
trace under the physical exponential with the phase-stripped swap. -/
theorem hamiltonian_trace_eq_swap_trace
    (ρ O : PairOperator) (A t ℏ : ℝ) :
    Matrix.trace (ρ *
      ((NormedSpace.exp
        (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
          exchangeHamiltonian A)).conjTranspose *
        O * NormedSpace.exp
          (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
            exchangeHamiltonian A))) =
      Matrix.trace (ρ *
        ((swapEvolution ((A * t / ℏ) / 2)).conjTranspose *
          O * swapEvolution ((A * t / ℏ) / 2))) := by
  let τ : ℝ := A * t / ℏ
  rw [exchange_hamiltonian_exponential_physical]
  have hcast : (((τ : ℂ) / 4) * Complex.I) =
      (((τ / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rfl
  change Matrix.trace (ρ *
    ((Complex.exp (((τ : ℂ) / 4) * Complex.I) •
      swapEvolution (τ / 2)).conjTranspose *
      O * (Complex.exp (((τ : ℂ) / 4) * Complex.I) •
        swapEvolution (τ / 2)))) = _
  rw [hcast, imaginary_global_phase_cancels]

/-- The physical matrix exponential generated by the source
Hamiltonian gives the printed first-spin history for every positive
unit-trace two-spin state. Here `τ = A t / ℏ`. -/
theorem physical_state_hamiltonian_history
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1)
    (A t ℏ : ℝ) (i : Fin 3) :
    Matrix.trace (ρ *
      ((NormedSpace.exp
        (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
          exchangeHamiltonian A)).conjTranspose *
        firstSlot (pauliAt i) *
        NormedSpace.exp
          (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
            exchangeHamiltonian A))) =
      (freeHistory (firstBlochOf ρ) (secondBlochOf ρ)
        (correlationBlochOf ρ) (A * t / ℏ) i : ℂ) := by
  let τ : ℝ := A * t / ℏ
  rw [exchange_hamiltonian_exponential_physical]
  have hcast : (((τ : ℂ) / 4) * Complex.I) =
      (((τ / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rfl
  change Matrix.trace (ρ *
    ((Complex.exp (((τ : ℂ) / 4) * Complex.I) •
      swapEvolution (τ / 2)).conjTranspose *
      firstSlot (pauliAt i) *
      (Complex.exp (((τ : ℂ) / 4) * Complex.I) •
        swapEvolution (τ / 2)))) = _
  rw [hcast, imaginary_global_phase_cancels]
  exact physical_state_evolved_trace_free_history ρ hρ htr i τ

/-- First-spin expectation after nonnegative elapsed time under the
source Hamiltonian. The formula is also defined for all real times. -/
noncomputable def hamiltonianReadout
    (ρ : PairOperator) (A t ℏ : ℝ) (i : Fin 3) : ℂ :=
  Matrix.trace (ρ *
    ((NormedSpace.exp
      (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
        exchangeHamiltonian A)).conjTranspose *
      firstSlot (pauliAt i) *
      NormedSpace.exp
        (((-((t / ℏ : ℝ) : ℂ)) * Complex.I) •
          exchangeHamiltonian A)))

/-- For the paper's positive coupling and positive `ℏ`, equal
physical readouts at every nonnegative time are equivalent to equal
marginals and a symmetric difference of correlations. -/
theorem physical_hamiltonian_history_equal_iff
    (ρ₁ ρ₂ : PairOperator)
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (htr₁ : Matrix.trace ρ₁ = 1)
    (htr₂ : Matrix.trace ρ₂ = 1)
    (A ℏ : ℝ) (hA : 0 < A) (hℏ : 0 < ℏ) :
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3,
      hamiltonianReadout ρ₁ A t ℏ i =
        hamiltonianReadout ρ₂ A t ℏ i) ↔
      firstBlochOf ρ₁ = firstBlochOf ρ₂ ∧
      secondBlochOf ρ₁ = secondBlochOf ρ₂ ∧
      (correlationBlochOf ρ₁ - correlationBlochOf ρ₂).transpose =
        correlationBlochOf ρ₁ - correlationBlochOf ρ₂ := by
  rw [← oriented_correlation_equal_iff_symmetric_difference]
  constructor
  · intro h
    have hphase (phase : ℝ) (hphase : 0 ≤ phase) :
        freeHistory (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase =
        freeHistory (firstBlochOf ρ₂) (secondBlochOf ρ₂)
          (correlationBlochOf ρ₂) phase := by
      let t : ℝ := phase * ℏ / A
      have ht : 0 ≤ t := by
        dsimp [t]
        positivity
      have hτ : A * t / ℏ = phase := by
        dsimp [t]
        field_simp [ne_of_gt hA, ne_of_gt hℏ]
      funext i
      have hi := h t ht i
      unfold hamiltonianReadout at hi
      rw [physical_state_hamiltonian_history ρ₁ hρ₁ htr₁,
        physical_state_hamiltonian_history ρ₂ hρ₂ htr₂,
        hτ] at hi
      exact Complex.ofReal_injective hi
    have hzero := hphase 0 (by norm_num)
    have hpi := hphase Real.pi (le_of_lt Real.pi_pos)
    have hhalf := hphase (Real.pi / 2) (by positivity)
    have ha : firstBlochOf ρ₁ = firstBlochOf ρ₂ := by
      simpa only [free_history_zero] using hzero
    have hb : secondBlochOf ρ₁ = secondBlochOf ρ₂ := by
      simpa only [free_history_pi] using hpi
    have hc : orientedCorrelation (correlationBlochOf ρ₁) =
        orientedCorrelation (correlationBlochOf ρ₂) := by
      rw [free_history_pi_half, free_history_pi_half, ha, hb] at hhalf
      funext i
      have hi := congrArg (fun v : Bloch3 => v i) hhalf
      linarith
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩ t ht i
    have hphase :=
      (free_history_equal_iff
        (firstBlochOf ρ₁) (secondBlochOf ρ₁)
        (firstBlochOf ρ₂) (secondBlochOf ρ₂)
        (correlationBlochOf ρ₁) (correlationBlochOf ρ₂)).2
          ⟨ha, hb, hc⟩ (A * t / ℏ)
    unfold hamiltonianReadout
    rw [physical_state_hamiltonian_history ρ₁ hρ₁ htr₁,
      physical_state_hamiltonian_history ρ₂ hρ₂ htr₂,
      hphase]

/-- Every nonzero symmetric hidden direction is realized by two
distinct physical density matrices that remain indistinguishable
under the Hamiltonian evolution at every nonnegative time. -/
theorem symmetric_hidden_direction_hamiltonian_witnesses
    (T : Correlation3) (hSym : T.transpose = T) (hT : T ≠ 0)
    (A ℏ : ℝ) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3,
        hamiltonianReadout ρ₀ A t ℏ i =
          hamiltonianReadout ρ₁ A t ℏ i := by
  obtain ⟨ρ₀, ρ₁, hρ₀, hρ₁, htr₀, htr₁, hne, hread⟩ :=
    symmetric_hidden_direction_has_physical_witnesses T hSym hT
  refine ⟨ρ₀, ρ₁, hρ₀, hρ₁, htr₀, htr₁, hne, ?_⟩
  intro t ht i
  unfold hamiltonianReadout
  rw [hamiltonian_trace_eq_swap_trace,
    hamiltonian_trace_eq_swap_trace]
  exact hread (A * t / ℏ) i

end Continuance.SpinReadout
