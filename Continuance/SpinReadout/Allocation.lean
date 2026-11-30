import Continuance.SpinReadout.PositivityProjection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# PUB05 Proposition 7.3: source-bound covariance and continuous allocation

The exact rational inverse fixes every column weight. Given the source's
diagonal covariance formula for independent binary sample means, matrix
algebra gives the squared Frobenius risk, the maximally mixed state attains
its worst case, and Cauchy-Schwarz proves the positive-real allocation
optimum. AllocationShots binds these formulas to the explicit independent
binary-shot law and its actual expected matrix Frobenius loss.
-/

namespace Continuance.SpinReadout

def sourceColumnWeightQ (i : Fin 15) : ℚ :=
  ∑ j : Fin 15, (sourceInverseQ j i) ^ 2

def sourceColumnWeightsQ : Fin 15 → ℚ :=
  ![(11/4 : ℚ), 11/4, 19/4, 11/4, 11/4, 19/4,
    4, 6, 6, 3, 6, 6, 8, 3, 3]

theorem source_column_weights_exact :
    sourceColumnWeightQ = sourceColumnWeightsQ := by
  funext i
  fin_cases i <;>
    norm_num [sourceColumnWeightQ, sourceColumnWeightsQ,
      sourceInverseQ, Fin.sum_univ_succ]

def sourceColumnWeight (i : Fin 15) : ℝ :=
  (sourceColumnWeightQ i : ℝ)

theorem source_column_weights_pos (i : Fin 15) :
    0 < sourceColumnWeight i := by
  rw [sourceColumnWeight, source_column_weights_exact]
  fin_cases i <;> norm_num [sourceColumnWeightsQ]

noncomputable def sourceRootWeightSum : ℝ :=
  ∑ i : Fin 15, Real.sqrt (sourceColumnWeight i)

theorem source_root_weight_sum_pos : 0 < sourceRootWeightSum := by
  unfold sourceRootWeightSum
  exact Finset.sum_pos (by
    intro i hi
    exact Real.sqrt_pos.mpr (source_column_weights_pos i))
    (by simp)

noncomputable def sourceOptimalAllocation (B : ℝ) (i : Fin 15) : ℝ :=
  B * Real.sqrt (sourceColumnWeight i) / sourceRootWeightSum

theorem source_optimal_allocation_pos (B : ℝ) (hB : 0 < B)
    (i : Fin 15) :
    0 < sourceOptimalAllocation B i := by
  unfold sourceOptimalAllocation
  exact div_pos (mul_pos hB (Real.sqrt_pos.mpr
    (source_column_weights_pos i))) source_root_weight_sum_pos

theorem source_optimal_allocation_budget (B : ℝ) :
    (∑ i : Fin 15, sourceOptimalAllocation B i) = B := by
  simp only [sourceOptimalAllocation]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  rw [show (∑ i : Fin 15, Real.sqrt (sourceColumnWeight i)) =
    sourceRootWeightSum by rfl]
  exact mul_div_cancel_right₀ B (ne_of_gt source_root_weight_sum_pos)

noncomputable def sourceAllocationRisk (N : Fin 15 → ℝ) : ℝ :=
  (∑ i : Fin 15, sourceColumnWeight i / N i) / 4

theorem source_allocation_risk_lower
    (B : ℝ) (_hB : 0 < B) (N : Fin 15 → ℝ)
    (hN : ∀ i, 0 < N i)
    (hbudget : (∑ i : Fin 15, N i) = B) :
    sourceRootWeightSum ^ 2 / (4 * B) ≤ sourceAllocationRisk N := by
  have hcs := Finset.sq_sum_div_le_sum_sq_div
    (Finset.univ : Finset (Fin 15))
    (fun i => Real.sqrt (sourceColumnWeight i))
    (g := N) (by intro i hi; exact hN i)
  simp_rw [Real.sq_sqrt (le_of_lt (source_column_weights_pos _))] at hcs
  change sourceRootWeightSum ^ 2 /
    (∑ i : Fin 15, N i) ≤
    ∑ i : Fin 15, sourceColumnWeight i / N i at hcs
  rw [hbudget] at hcs
  unfold sourceAllocationRisk
  have hquarter := div_le_div_of_nonneg_right hcs (by norm_num : (0 : ℝ) ≤ 4)
  convert hquarter using 1; ring

theorem source_optimal_allocation_risk
    (B : ℝ) (hB : 0 < B) :
    sourceAllocationRisk (sourceOptimalAllocation B) =
      sourceRootWeightSum ^ 2 / (4 * B) := by
  have hterm (i : Fin 15) :
      sourceColumnWeight i / sourceOptimalAllocation B i =
        sourceRootWeightSum * Real.sqrt (sourceColumnWeight i) / B := by
    have hw := Real.sq_sqrt (le_of_lt (source_column_weights_pos i))
    have hs : Real.sqrt (sourceColumnWeight i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (source_column_weights_pos i))
    have hS : sourceRootWeightSum ≠ 0 :=
      ne_of_gt source_root_weight_sum_pos
    have hB0 : B ≠ 0 := ne_of_gt hB
    unfold sourceOptimalAllocation
    field_simp
    nlinarith
  unfold sourceAllocationRisk
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change (sourceRootWeightSum * sourceRootWeightSum / B) / 4 =
    sourceRootWeightSum ^ 2 / (4 * B)
  ring

def sourceCovariance (q : Fin 15 → ℝ) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  sourceInverseR * Matrix.diagonal q * sourceInverseR.transpose

theorem source_covariance_trace (q : Fin 15 → ℝ) :
    Matrix.trace (sourceCovariance q) =
      ∑ i : Fin 15, sourceColumnWeight i * q i := by
  unfold sourceCovariance
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Matrix.diagonal_apply]
  simp
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold sourceColumnWeight sourceColumnWeightQ sourceInverseR
  simp only [← pow_two]
  norm_cast

noncomputable def sourceMeanVariance (y N : Fin 15 → ℝ) (i : Fin 15) : ℝ :=
  (1 - y i ^ 2) / N i

noncomputable def sourceMeanCovariance (y N : Fin 15 → ℝ) :
    Matrix (Fin 15) (Fin 15) ℝ :=
  sourceCovariance (sourceMeanVariance y N)

noncomputable def sourceMeanSquareFrobeniusRisk
    (y N : Fin 15 → ℝ) : ℝ :=
  Matrix.trace (sourceMeanCovariance y N) / 4

theorem source_mean_square_risk_formula (y N : Fin 15 → ℝ) :
    sourceMeanSquareFrobeniusRisk y N =
      (∑ i : Fin 15,
        sourceColumnWeight i * (1 - y i ^ 2) / N i) / 4 := by
  unfold sourceMeanSquareFrobeniusRisk sourceMeanCovariance
  rw [source_covariance_trace]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold sourceMeanVariance
  ring

theorem source_mean_square_risk_le_zero_mean
    (y N : Fin 15 → ℝ) (hN : ∀ i, 0 < N i) :
    sourceMeanSquareFrobeniusRisk y N ≤ sourceAllocationRisk N := by
  rw [source_mean_square_risk_formula]
  unfold sourceAllocationRisk
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 4)
  apply Finset.sum_le_sum
  intro i hi
  have hw := source_column_weights_pos i
  have hn := hN i
  have hy : 1 - y i ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y i)]
  calc
    sourceColumnWeight i * (1 - y i ^ 2) / N i ≤
        sourceColumnWeight i * 1 / N i :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy hw.le) hn.le
    _ = sourceColumnWeight i / N i := by ring

theorem source_zero_mean_risk (N : Fin 15 → ℝ) :
    sourceMeanSquareFrobeniusRisk 0 N = sourceAllocationRisk N := by
  rw [source_mean_square_risk_formula]
  simp [sourceAllocationRisk]

noncomputable def sourcePhysicalModelRisk
    (v : EuclideanSpace ℝ (Fin 15)) (N : Fin 15 → ℝ) : ℝ :=
  sourceMeanSquareFrobeniusRisk
    (sourceMeasurementR.mulVec v.ofLp) N

theorem source_model_means_are_schedule
    (v : EuclideanSpace ℝ (Fin 15)) :
    sourceMeasurementR.mulVec v.ofLp =
      sourceSchedule (sourceCoordinatesData v.ofLp) := by
  rw [source_schedule_matrix, source_coordinates_data_right_inverse]

theorem source_zero_physical_model_risk (N : Fin 15 → ℝ) :
    sourcePhysicalModelRisk 0 N = sourceAllocationRisk N := by
  unfold sourcePhysicalModelRisk
  simpa using source_zero_mean_risk N

theorem source_zero_physical : (0 : EuclideanSpace ℝ (Fin 15)) ∈
    physicalCoordinateSet := by
  have h0 := source_coordinate_state_posSemidef (0 : Fin 15 → ℝ) (by
    intro j
    norm_num)
  simpa [physicalCoordinateSet] using h0

theorem source_physical_model_worst_case
    (N : Fin 15 → ℝ) (hN : ∀ i, 0 < N i) :
    (0 : EuclideanSpace ℝ (Fin 15)) ∈ physicalCoordinateSet ∧
    sourcePhysicalModelRisk 0 N = sourceAllocationRisk N ∧
    ∀ v ∈ physicalCoordinateSet,
      sourcePhysicalModelRisk v N ≤ sourceAllocationRisk N := by
  refine ⟨source_zero_physical, ?_, ?_⟩
  · exact source_zero_physical_model_risk N
  · intro v hv
    exact source_mean_square_risk_le_zero_mean _ N hN

noncomputable def sourcePhysicalRiskSup (N : Fin 15 → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet,
    r = sourcePhysicalModelRisk v N}

theorem source_physical_risk_sup_eq
    (N : Fin 15 → ℝ) (hN : ∀ i, 0 < N i) :
    sourcePhysicalRiskSup N = sourceAllocationRisk N := by
  unfold sourcePhysicalRiskSup
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨sourcePhysicalModelRisk 0 N, ⟨0, source_zero_physical, rfl⟩⟩
    · rintro r ⟨v, hv, rfl⟩
      exact (source_physical_model_worst_case N hN).2.2 v hv
  · have hb : BddAbove {r : ℝ | ∃ v ∈ physicalCoordinateSet,
        r = sourcePhysicalModelRisk v N} := by
      refine ⟨sourceAllocationRisk N, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      exact (source_physical_model_worst_case N hN).2.2 v hv
    apply le_csSup hb
    exact ⟨0, source_zero_physical, (source_zero_physical_model_risk N).symm⟩

theorem source_allocation_minimax_covariance_model
    (B : ℝ) (hB : 0 < B) :
    (∀ i : Fin 15, 0 < sourceOptimalAllocation B i) ∧
    (∑ i : Fin 15, sourceOptimalAllocation B i) = B ∧
    sourcePhysicalRiskSup (sourceOptimalAllocation B) =
      sourceRootWeightSum ^ 2 / (4 * B) ∧
    ∀ N : Fin 15 → ℝ, (∀ i, 0 < N i) →
      (∑ i : Fin 15, N i) = B →
      sourcePhysicalRiskSup (sourceOptimalAllocation B) ≤
        sourcePhysicalRiskSup N := by
  have hpos := source_optimal_allocation_pos B hB
  have hbudget := source_optimal_allocation_budget B
  have hmin : sourcePhysicalRiskSup (sourceOptimalAllocation B) =
      sourceRootWeightSum ^ 2 / (4 * B) := by
    rw [source_physical_risk_sup_eq _ hpos,
      source_optimal_allocation_risk B hB]
  refine ⟨hpos, hbudget, hmin, ?_⟩
  intro N hN hsum
  rw [source_physical_risk_sup_eq _ hpos,
    source_physical_risk_sup_eq _ hN,
    source_optimal_allocation_risk B hB]
  exact source_allocation_risk_lower B hB N hN hsum

end Continuance.SpinReadout
