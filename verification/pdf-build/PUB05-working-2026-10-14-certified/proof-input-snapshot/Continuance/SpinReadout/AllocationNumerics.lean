import Continuance.SpinReadout.AllocationShots

/-!
# PUB05: exact certificates for the 30,000-shot allocation example

The frozen supplement's positive integer counts sum to 30,000. Exact
rational arithmetic certifies the rounded design and equal allocation risks;
rational square-root intervals certify the continuous optimum's printed
digits. The risks are joined to the checked physical worst-state shot model.
No claim of exact integer optimality is made.
-/

namespace Continuance.SpinReadout

def sourceRoundedAllocation : Fin 15 → ℕ :=
  ![1615, 1615, 2122, 1615, 1615, 2122, 1947, 2385,
    2385, 1686, 2384, 2384, 2753, 1686, 1686]

theorem source_rounded_allocation_pos (i : Fin 15) :
    0 < sourceRoundedAllocation i := by
  fin_cases i <;> norm_num [sourceRoundedAllocation]

theorem source_rounded_allocation_budget :
    (∑ i : Fin 15, sourceRoundedAllocation i) = 30000 := by
  norm_num [sourceRoundedAllocation, Fin.sum_univ_succ]

theorem source_rounded_allocation_risk_exact :
    sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) =
      (322546865359508699 / 40762285555922474610 : ℝ) := by
  norm_num [sourceAllocationRisk, sourceColumnWeight,
    source_column_weights_exact, sourceColumnWeightsQ, sourceRoundedAllocation,
    Fin.sum_univ_succ]

theorem source_rounded_allocation_risk_decimal :
    (7912874875 / 1000000000000 : ℝ) <
      sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) ∧
    sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) <
      (7912874885 / 1000000000000 : ℝ) := by
  rw [source_rounded_allocation_risk_exact]
  constructor <;> norm_num

theorem source_equal_allocation_risk_exact :
    sourceAllocationRisk (fun _ => 2000) = (81875 / 10000000 : ℝ) := by
  norm_num [sourceAllocationRisk, sourceColumnWeight,
    source_column_weights_exact, sourceColumnWeightsQ, Fin.sum_univ_succ]

theorem source_root_weight_sum_grouped :
    sourceRootWeightSum = 4 * Real.sqrt (11 / 4) + 2 * Real.sqrt (19 / 4) +
      2 + 4 * Real.sqrt 6 + 3 * Real.sqrt 3 + Real.sqrt 8 := by
  norm_num [sourceRootWeightSum, sourceColumnWeight,
    source_column_weights_exact, sourceColumnWeightsQ, Fin.sum_univ_succ,
    Real.sqrt_div]
  ring

theorem source_root_weight_sum_interval :
    (308146870428359 / 10000000000000 : ℝ) < sourceRootWeightSum ∧
    sourceRootWeightSum < (308146870428373 / 10000000000000 : ℝ) := by
  have h11lo : (16583123951776 / 10000000000000 : ℝ) < Real.sqrt (11/4) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h11hi : Real.sqrt (11/4) < (16583123951777 / 10000000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h19lo : (21794494717703 / 10000000000000 : ℝ) < Real.sqrt (19/4) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h19hi : Real.sqrt (19/4) < (21794494717704 / 10000000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h3lo : (17320508075688 / 10000000000000 : ℝ) < Real.sqrt 3 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3hi : Real.sqrt 3 < (17320508075689 / 10000000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h6lo : (24494897427831 / 10000000000000 : ℝ) < Real.sqrt 6 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h6hi : Real.sqrt 6 < (24494897427832 / 10000000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h8lo : (28284271247461 / 10000000000000 : ℝ) < Real.sqrt 8 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h8hi : Real.sqrt 8 < (28284271247462 / 10000000000000 : ℝ) := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [source_root_weight_sum_grouped]
  constructor <;> linarith

theorem source_continuous_allocation_risk_decimal :
    (7912874475 / 1000000000000 : ℝ) <
      sourceAllocationRisk (sourceOptimalAllocation 30000) ∧
    sourceAllocationRisk (sourceOptimalAllocation 30000) <
      (7912874485 / 1000000000000 : ℝ) := by
  rw [source_optimal_allocation_risk _ (by norm_num)]
  obtain ⟨hlo, hhi⟩ := source_root_weight_sum_interval
  have hs : 0 < sourceRootWeightSum := source_root_weight_sum_pos
  constructor <;> nlinarith

theorem source_rounded_allocation_physical_risk :
    sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet,
      r = sourcePhysicalShotRisk sourceRoundedAllocation v} =
      (322546865359508699 / 40762285555922474610 : ℝ) := by
  rw [source_physical_shot_risk_sup _ source_rounded_allocation_pos,
    source_rounded_allocation_risk_exact]

theorem source_equal_allocation_physical_risk :
    sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet,
      r = sourcePhysicalShotRisk (fun _ => 2000) v} = (81875 / 10000000 : ℝ) := by
  rw [source_physical_shot_risk_sup _ (by intro i; norm_num)]
  exact source_equal_allocation_risk_exact

theorem source_rounded_allocation_better_than_equal :
    sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) <
      sourceAllocationRisk (fun _ => 2000) := by
  rw [source_rounded_allocation_risk_exact, source_equal_allocation_risk_exact]
  norm_num

theorem source_continuous_allocation_physical_risk_decimal :
    (7912874475 / 1000000000000 : ℝ) <
      sourcePhysicalRiskSup (sourceOptimalAllocation 30000) ∧
    sourcePhysicalRiskSup (sourceOptimalAllocation 30000) <
      (7912874485 / 1000000000000 : ℝ) := by
  rw [source_physical_risk_sup_eq _
    (source_optimal_allocation_pos _ (by norm_num))]
  exact source_continuous_allocation_risk_decimal

theorem source_allocation_relative_improvement :
    (3345 / 100000 : ℝ) <
      1 - sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) /
        sourceAllocationRisk (fun _ => 2000) ∧
    1 - sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) /
        sourceAllocationRisk (fun _ => 2000) < (3355 / 100000 : ℝ) := by
  rw [source_rounded_allocation_risk_exact, source_equal_allocation_risk_exact]
  constructor <;> norm_num

theorem source_continuous_allocation_relative_improvement :
    (3345 / 100000 : ℝ) <
      1 - sourceAllocationRisk (sourceOptimalAllocation 30000) /
        sourceAllocationRisk (fun _ => 2000) ∧
    1 - sourceAllocationRisk (sourceOptimalAllocation 30000) /
        sourceAllocationRisk (fun _ => 2000) < (3355 / 100000 : ℝ) := by
  rw [source_equal_allocation_risk_exact]
  obtain ⟨hlo, hhi⟩ := source_continuous_allocation_risk_decimal
  constructor <;> linarith

theorem source_allocation_example_theorem :
    (∀ i : Fin 15, 0 < sourceRoundedAllocation i) ∧
    (∑ i : Fin 15, sourceRoundedAllocation i) = 30000 ∧
    sourceAllocationRisk (fun _ => 2000) = (81875 / 10000000 : ℝ) ∧
    ((7912874875 / 1000000000000 : ℝ) <
      sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) ∧
      sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) <
        (7912874885 / 1000000000000 : ℝ)) ∧
    ((7912874475 / 1000000000000 : ℝ) <
      sourceAllocationRisk (sourceOptimalAllocation 30000) ∧
      sourceAllocationRisk (sourceOptimalAllocation 30000) <
        (7912874485 / 1000000000000 : ℝ)) ∧
    sSup {r : ℝ | ∃ v ∈ physicalCoordinateSet,
      r = sourcePhysicalShotRisk sourceRoundedAllocation v} =
      sourceAllocationRisk (fun i => (sourceRoundedAllocation i : ℝ)) := by
  exact ⟨source_rounded_allocation_pos, source_rounded_allocation_budget,
    source_equal_allocation_risk_exact, source_rounded_allocation_risk_decimal,
    source_continuous_allocation_risk_decimal,
    source_physical_shot_risk_sup _ source_rounded_allocation_pos⟩

end Continuance.SpinReadout
