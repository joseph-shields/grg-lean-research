import Continuance.SpinReadout.FiniteSchedule

/-!
# PUB05: fifteen scalar linear means are necessary

This proves the unnumbered lower-bound paragraph after Theorem 5.1.
The finite coordinate vector has fifteen independent real directions;
every direction can be scaled into the physical state space near the
maximally mixed state.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Kronecker

private theorem first_slot_pauli_square (i : Fin 3) :
    firstSlot (pauliAt i) * firstSlot (pauliAt i) = 1 := by
  rw [firstSlot, ← Matrix.mul_kronecker_mul,
    pauli_square, one_mul, Matrix.one_kronecker_one]

private theorem second_slot_pauli_square (i : Fin 3) :
    secondSlot (pauliAt i) * secondSlot (pauliAt i) = 1 := by
  rw [secondSlot, ← Matrix.mul_kronecker_mul,
    pauli_square, one_mul, Matrix.one_kronecker_one]

/-- Pauli operators in exactly the printed fifteen-coordinate order. -/
def sourcePauliBasis : Fin 15 → PairOperator :=
  ![firstSlot (pauliAt 0), firstSlot (pauliAt 1), firstSlot (pauliAt 2),
    secondSlot (pauliAt 0), secondSlot (pauliAt 1), secondSlot (pauliAt 2),
    pairPauli 0 0, pairPauli 0 1, pairPauli 0 2,
    pairPauli 1 0, pairPauli 1 1, pairPauli 1 2,
    pairPauli 2 0, pairPauli 2 1, pairPauli 2 2]

theorem source_pauli_basis_isHermitian (j : Fin 15) :
    (sourcePauliBasis j).IsHermitian := by
  fin_cases j <;> simp [sourcePauliBasis, first_slot_pauli_isHermitian,
    second_slot_pauli_isHermitian, pair_pauli_isHermitian]

theorem source_pauli_basis_square (j : Fin 15) :
    sourcePauliBasis j * sourcePauliBasis j = 1 := by
  fin_cases j <;> simp [sourcePauliBasis, first_slot_pauli_square,
    second_slot_pauli_square, pair_pauli_square]

private theorem one_add_bounded_involution_posSemidef
    (P : PairOperator) (hP : P.IsHermitian) (hsq : P * P = 1)
    (c : ℝ) (hc : |c| ≤ 1) :
    ((1 : PairOperator) + (c : ℂ) • P).PosSemidef := by
  have hplus := one_add_hermitian_involution_posSemidef P hP hsq
  have hminus : ((1 : PairOperator) - P).PosSemidef := by
    have hneg : (-P) * (-P) = 1 := by simpa using hsq
    simpa [sub_eq_add_neg] using
      one_add_hermitian_involution_posSemidef (-P) hP.neg hneg
  have hpos : 0 ≤ (1 + c) / 2 := by
    have := (abs_le.mp hc).1
    linarith
  have hneg : 0 ≤ (1 - c) / 2 := by
    have := (abs_le.mp hc).2
    linarith
  have hmix := (hplus.smul hpos).add (hminus.smul hneg)
  have heq : ((1 + c) / 2 : ℝ) • ((1 : PairOperator) + P) +
      ((1 - c) / 2 : ℝ) • ((1 : PairOperator) - P) =
      1 + (c : ℂ) • P := by
    ext r s
    simp [Matrix.smul_apply]
    ring
  rwa [heq] at hmix

noncomputable def sourcePauliAverage (v : Fin 15 → ℝ) : PairOperator :=
  (1 / 15 : ℝ) • ∑ j : Fin 15,
    ((1 : PairOperator) + (v j : ℂ) • sourcePauliBasis j)

theorem source_pauli_average_posSemidef (v : Fin 15 → ℝ)
    (hv : ∀ j, |v j| ≤ 1) :
    (sourcePauliAverage v).PosSemidef := by
  unfold sourcePauliAverage
  exact (Matrix.posSemidef_sum Finset.univ (by
    intro j hj
    exact one_add_bounded_involution_posSemidef
      (sourcePauliBasis j) (source_pauli_basis_isHermitian j)
      (source_pauli_basis_square j) (v j) (hv j))).smul
        (by norm_num : (0 : ℝ) ≤ 1 / 15)

theorem bloch_density_source_coordinates (v : Fin 15 → ℝ) :
    blochDensity (sourceCoordinatesData v).1
      (sourceCoordinatesData v).2.1 (sourceCoordinatesData v).2.2 =
      (1 / 4 : ℝ) • sourcePauliAverage (fun j => 15 * v j) := by
  simp [blochDensity, sourceCoordinatesData, sourcePauliAverage,
    sourcePauliBasis, firstBlochSum, secondBlochSum,
    correlationBlochSum, Fin.sum_univ_succ]
  module

noncomputable def sourceCoordinateState (v : Fin 15 → ℝ) : PairOperator :=
  blochDensity (sourceCoordinatesData v).1
    (sourceCoordinatesData v).2.1 (sourceCoordinatesData v).2.2

theorem source_coordinates_data_right_inverse (v : Fin 15 → ℝ) :
    sourceStateCoordinates (sourceCoordinatesData v) = v := by
  funext j
  fin_cases j <;> rfl

theorem source_coordinate_state_coordinates (v : Fin 15 → ℝ) :
    sourceStateCoordinates
      (firstBlochOf (sourceCoordinateState v),
       secondBlochOf (sourceCoordinateState v),
       correlationBlochOf (sourceCoordinateState v)) = v := by
  simpa [sourceCoordinateState] using source_coordinates_data_right_inverse v

theorem source_coordinate_state_injective :
    Function.Injective sourceCoordinateState := by
  intro v w h
  have hv := congrArg (fun ρ : PairOperator =>
    sourceStateCoordinates
      (firstBlochOf ρ, secondBlochOf ρ, correlationBlochOf ρ)) h
  simpa only [source_coordinate_state_coordinates] using hv

theorem source_coordinate_state_posSemidef (v : Fin 15 → ℝ)
    (hv : ∀ j, |15 * v j| ≤ 1) :
    (sourceCoordinateState v).PosSemidef := by
  rw [sourceCoordinateState, bloch_density_source_coordinates]
  exact (source_pauli_average_posSemidef _ hv).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 4)

theorem source_coordinate_state_trace_one (v : Fin 15 → ℝ) :
    Matrix.trace (sourceCoordinateState v) = 1 :=
  bloch_density_trace_one _ _ _

noncomputable def sourceWitnessScale (v : Fin 15 → ℝ) : ℝ :=
  1 / (15 * (1 + ∑ j : Fin 15, |v j|))

theorem source_witness_scale_pos (v : Fin 15 → ℝ) :
    0 < sourceWitnessScale v := by
  unfold sourceWitnessScale
  apply one_div_pos.mpr
  have hsum : 0 ≤ ∑ j : Fin 15, |v j| :=
    Finset.sum_nonneg (by intro j hj; exact abs_nonneg _)
  positivity

theorem source_witness_scale_bound (v : Fin 15 → ℝ) (j : Fin 15) :
    |15 * (sourceWitnessScale v • v) j| ≤ 1 := by
  let C : ℝ := ∑ k : Fin 15, |v k|
  have hC : 0 ≤ C := Finset.sum_nonneg (by intro k hk; exact abs_nonneg _)
  have hterm : |v j| ≤ C :=
    Finset.single_le_sum (fun k hk => abs_nonneg (v k)) (Finset.mem_univ j)
  have hden : 0 < 1 + C := by linarith
  have hscale : sourceWitnessScale v = 1 / (15 * (1 + C)) := rfl
  rw [Pi.smul_apply, smul_eq_mul, hscale, abs_mul, abs_mul]
  have hfactor : |15| * |1 / (15 * (1 + C))| = 1 / (1 + C) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 15),
      abs_of_pos (one_div_pos.mpr (by positivity))]
    field_simp
  rw [← mul_assoc, hfactor]
  calc
    (1 / (1 + C)) * |v j| = |v j| / (1 + C) := by ring
    _ ≤ 1 := (div_le_one hden).mpr (by linarith)

/-- Every nonzero real direction gives two distinct physical states
near the maximally mixed state, with that direction as their Bloch
coordinate difference up to a strictly positive scale. -/
theorem nonzero_source_direction_physical_witnesses
    (v : Fin 15 → ℝ) (hv : v ≠ 0) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      sourceStateCoordinates
        (firstBlochOf ρ₁, secondBlochOf ρ₁, correlationBlochOf ρ₁) =
        sourceWitnessScale v • v ∧
      sourceStateCoordinates
        (firstBlochOf ρ₀, secondBlochOf ρ₀, correlationBlochOf ρ₀) = 0 := by
  let ε := sourceWitnessScale v
  have hε : 0 < ε := source_witness_scale_pos v
  have hnonzero : ε • v ≠ 0 := smul_ne_zero (ne_of_gt hε) hv
  refine ⟨sourceCoordinateState 0, sourceCoordinateState (ε • v),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact source_coordinate_state_posSemidef 0 (by simp)
  · exact source_coordinate_state_posSemidef _
      (source_witness_scale_bound v)
  · exact source_coordinate_state_trace_one 0
  · exact source_coordinate_state_trace_one _
  · intro heq
    have := source_coordinate_state_injective heq
    exact hnonzero this.symm
  · exact source_coordinate_state_coordinates _
  · exact source_coordinate_state_coordinates _

/-- An arbitrary linear readout into fewer than fifteen real scalar
means identifies two distinct positive unit-trace two-spin states.
This is the source paragraph's scalar-count lower bound. -/
theorem fewer_than_fifteen_linear_means_noninjective
    (m : ℕ) (hm : m < 15)
    (F : (Fin 15 → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      F (sourceStateCoordinates
        (firstBlochOf ρ₀, secondBlochOf ρ₀, correlationBlochOf ρ₀)) =
      F (sourceStateCoordinates
        (firstBlochOf ρ₁, secondBlochOf ρ₁, correlationBlochOf ρ₁)) := by
  have hdim : Module.finrank ℝ (Fin m → ℝ) <
      Module.finrank ℝ (Fin 15 → ℝ) := by
    simpa only [Module.finrank_fin_fun] using hm
  have hker : LinearMap.ker F ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hvker, hvnonzero⟩ := (LinearMap.ker F).ne_bot_iff.mp hker
  have hF : F v = 0 := LinearMap.mem_ker.mp hvker
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hcoord₁, hcoord₀⟩ :=
    nonzero_source_direction_physical_witnesses v hvnonzero
  refine ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, ?_⟩
  rw [hcoord₀, hcoord₁]
  simp [map_smul, hF]

end Continuance.SpinReadout
