import Continuance.SpinReadout.FiniteShots

/-!
# PUB05 Proposition 7.3: physical finite-shot law and continuous minimax design

The already-checked unitary preparations and swap evolution identify all
fifteen scheduled means with Hermitian involutory observables. Positivity
and unit trace bound those means by one, making the independent binary-shot
product law a genuine finite probability distribution. Its actual integer-
shot matrix loss agrees with the checked continuous covariance-model risk.
Positive real allocations are a design relaxation; exact integer optimality
is not asserted.
-/

namespace Continuance.SpinReadout
open scoped ComplexOrder

theorem physical_involution_mean_bound (ρ P : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (hP : P.IsHermitian) (hsq : P * P = 1) :
    |(Matrix.trace (ρ * P)).re| ≤ 1 := by
  have hplus (Q : PairOperator) (hQ : Q.IsHermitian) (hQQ : Q * Q = 1) :
      0 ≤ 1 + (Matrix.trace (ρ * Q)).re := by
    have hp := (hρ.conjTranspose_mul_mul_same (1 + Q)).trace_nonneg
    have hr := (Complex.nonneg_iff.mp hp).1
    have hself : ((1 : PairOperator) + Q).conjTranspose = 1 + Q := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hQ.eq]
    have heq : Matrix.trace (((1 : PairOperator) + Q).conjTranspose *
        ρ * (1 + Q)) = 2 * (Matrix.trace ρ + Matrix.trace (ρ * Q)) := by
      calc
        _ = Matrix.trace (((1 : PairOperator) + Q) * (1 + Q) * ρ) := by
          rw [hself, Matrix.trace_mul_cycle]
        _ = Matrix.trace (ρ * (((1 : PairOperator) + Q) * (1 + Q))) :=
          Matrix.trace_mul_comm _ _
        _ = _ := by
          simp [mul_add, add_mul, hQQ, Matrix.trace_add]
          ring
    rw [heq, htr] at hr
    simp at hr
    linarith
  have hlo := hplus P hP hsq
  have hneg : (-P) * (-P) = 1 := by simpa using hsq
  have hhi := hplus (-P) hP.neg hneg
  simp only [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem physical_prepared_history_mean_bound (V : SpinOperator)
    (hV : V.conjTranspose * V = 1) (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1)
    (phase : ℝ) (i : Fin 3) :
    |physicalPreparedHistory V ρ phase i| ≤ 1 := by
  let U := swapEvolution (phase / 2)
  let P := firstSlot (pauliAt i)
  have hU : U.conjTranspose * U = 1 := swap_evolution_unitary _
  have hUU : U * U.conjTranspose = 1 := (mul_eq_one_comm).mpr hU
  have hP : P * P = 1 := by
    dsimp [P]
    rw [firstSlot, ← Matrix.mul_kronecker_mul, pauli_square,
      one_mul, Matrix.one_kronecker_one]
  have hC : (U.conjTranspose * P * U).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul U (first_slot_pauli_isHermitian i)
  have hCC : (U.conjTranspose * P * U) * (U.conjTranspose * P * U) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U.conjTranspose (P * U), hUU, Matrix.one_mul]
    rw [← Matrix.mul_assoc P P U, hP, Matrix.one_mul, hU]
  exact physical_involution_mean_bound (firstSpinPrepared V ρ)
    (U.conjTranspose * P * U) (first_spin_prepared_posSemidef V ρ hρ)
    (first_spin_prepared_trace_one V hV ρ htr) hC hCC

theorem physical_source_schedule_mean_bound (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) (i : Fin 15) :
    |physicalSourceSchedule ρ i| ≤ 1 := by
  have hI := physical_prepared_history_mean_bound 1 (by simp) ρ hρ htr
  have hX := physical_prepared_history_mean_bound quarterSpinX
    quarter_spin_x_unitary ρ hρ htr
  have hY := physical_prepared_history_mean_bound quarterSpinY
    quarter_spin_y_unitary ρ hρ htr
  have hZ := physical_prepared_history_mean_bound quarterSpinZ
    quarter_spin_z_unitary ρ hρ htr
  fin_cases i <;> simp [physicalSourceSchedule, hI, hX, hY, hZ]

theorem source_physical_means_bound (v : EuclideanSpace ℝ (Fin 15))
    (hv : v ∈ physicalCoordinateSet) (i : Fin 15) :
    |sourceMeasurementR.mulVec v.ofLp i| ≤ 1 := by
  have hs := physical_source_schedule_eq (sourceCoordinateState v.ofLp)
    hv (source_coordinate_state_trace_one v.ofLp)
  rw [source_schedule_matrix, source_coordinate_state_coordinates] at hs
  rw [← hs]
  exact physical_source_schedule_mean_bound (sourceCoordinateState v.ofLp)
    hv (source_coordinate_state_trace_one v.ofLp) i

theorem source_physical_shot_law (n : Fin 15 → ℕ)
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet) :
    (∑ ω : sourceShotIndex n → Bool,
      jointBinaryMass (fun s => sourceMeasurementR.mulVec v.ofLp s.1) ω) = 1 ∧
    ∀ ω : sourceShotIndex n → Bool,
      0 ≤ jointBinaryMass (fun s => sourceMeasurementR.mulVec v.ofLp s.1) ω := by
  refine ⟨joint_binary_mass_sum _, ?_⟩
  intro ω
  apply joint_binary_mass_nonneg
    (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
  intro s
  exact source_physical_means_bound v hv s.1

theorem source_shot_physical_unbiased (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (v : EuclideanSpace ℝ (Fin 15)) (j : Fin 15) :
    finiteShotExpectation
      (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
      (fun ω => (sourceShotRaw n ω).ofLp j) = v.ofLp j := by
  simpa only [Matrix.mulVec_mulVec, source_inverse_real_left, Matrix.one_mulVec]
    using source_shot_raw_unbiased n hn (sourceMeasurementR.mulVec v.ofLp) j

theorem source_shot_physical_covariance (n : Fin 15 → ℕ)
    (hn : ∀ i, 0 < n i) (v : EuclideanSpace ℝ (Fin 15)) (j k : Fin 15) :
    finiteShotExpectation
      (fun s : sourceShotIndex n => sourceMeasurementR.mulVec v.ofLp s.1)
      (fun ω => ((sourceShotRaw n ω).ofLp j - v.ofLp j) *
        ((sourceShotRaw n ω).ofLp k - v.ofLp k)) =
      sourceMeanCovariance (sourceMeasurementR.mulVec v.ofLp)
        (fun i => (n i : ℝ)) j k := by
  simpa only [Matrix.mulVec_mulVec, source_inverse_real_left, Matrix.one_mulVec]
    using source_shot_raw_covariance n hn (sourceMeasurementR.mulVec v.ofLp) j k

theorem source_allocation_minimax_shots_and_relaxation
    (n : Fin 15 → ℕ) (hn : ∀ i, 0 < n i) (B : ℝ) (hB : 0 < B) :
    (∀ v ∈ physicalCoordinateSet,
      (∑ ω : sourceShotIndex n → Bool,
        jointBinaryMass (fun s => sourceMeasurementR.mulVec v.ofLp s.1) ω) = 1 ∧
      ∀ ω : sourceShotIndex n → Bool,
        0 ≤ jointBinaryMass (fun s => sourceMeasurementR.mulVec v.ofLp s.1) ω) ∧
    sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet, r = sourcePhysicalShotRisk n v} =
      sourceAllocationRisk (fun i => (n i : ℝ)) ∧
    ((∀ i : Fin 15, 0 < sourceOptimalAllocation B i) ∧
      (∑ i : Fin 15, sourceOptimalAllocation B i) = B ∧
      sourcePhysicalRiskSup (sourceOptimalAllocation B) =
        sourceRootWeightSum ^ 2 / (4 * B) ∧
      ∀ N : Fin 15 → ℝ, (∀ i, 0 < N i) → (∑ i : Fin 15, N i) = B →
        sourcePhysicalRiskSup (sourceOptimalAllocation B) ≤ sourcePhysicalRiskSup N) := by
  exact ⟨fun v hv => source_physical_shot_law n v hv,
    source_physical_shot_risk_sup n hn,
    source_allocation_minimax_covariance_model B hB⟩

end Continuance.SpinReadout
