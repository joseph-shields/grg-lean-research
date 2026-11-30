import Continuance.SourcePairFiltering.SharpContrast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# PUB04 Theorem 7.1: continuous class allocation

The instrumental variance and covariance clauses need their
probabilistic model and the exact table binding. This module starts
with the finite continuous-budget inequality and its attaining
allocation for positive class weights.
-/

namespace Continuance.SourcePairFiltering

variable {relationClass : Type*} [Fintype relationClass] [DecidableEq relationClass]

/-- The class-stratified variance objective for nonnegative
coefficient-noise weights and positive continuous trial counts. -/
noncomputable def allocationVariance
    (weight allocation : relationClass → ℝ) : ℝ :=
  ∑ s, weight s ^ 2 / allocation s

omit [DecidableEq relationClass] in
/-- Cauchy-Schwarz gives the sharp continuous-budget lower bound. -/
theorem continuous_allocation_lower_bound
    (weight allocation : relationClass → ℝ)
    (positive : ∀ s, 0 < allocation s) :
    (∑ s, weight s) ^ 2 / (∑ s, allocation s) ≤
      allocationVariance weight allocation := by
  exact Finset.sq_sum_div_le_sum_sq_div Finset.univ weight
    (fun s _ => positive s)

/-- The candidate continuous allocation is proportional to each
positive coefficient-noise weight. -/
noncomputable def optimalAllocation
    (weight : relationClass → ℝ) (budget : ℝ) (s : relationClass) : ℝ :=
  budget * weight s / ∑ t, weight t

omit [DecidableEq relationClass] in
/-- The proportional candidate uses exactly the declared budget. -/
theorem optimal_allocation_total
    (weight : relationClass → ℝ) (budget : ℝ)
    (weight_total_nonzero : (∑ s, weight s) ≠ 0) :
    (∑ s, optimalAllocation weight budget s) = budget := by
  simp only [optimalAllocation, ← Finset.sum_div,
    ← Finset.mul_sum]
  rw [mul_comm budget]
  exact mul_div_cancel_left₀ budget weight_total_nonzero

omit [DecidableEq relationClass] in
/-- A zero coefficient-noise weight receives no trials in the
proportional candidate. -/
theorem optimal_allocation_zero
    (weight : relationClass → ℝ) (budget : ℝ) (s : relationClass)
    (zero_weight : weight s = 0) :
    optimalAllocation weight budget s = 0 := by
  simp [optimalAllocation, zero_weight]

omit [DecidableEq relationClass] in
/-- The candidate trial fraction is exactly its normalized
coefficient-noise weight. -/
theorem optimal_allocation_fraction
    (weight : relationClass → ℝ) (budget : ℝ)
    (budget_nonzero : budget ≠ 0)
    (s : relationClass) :
    optimalAllocation weight budget s / budget =
      weight s / ∑ t, weight t := by
  unfold optimalAllocation
  field_simp

omit [DecidableEq relationClass] in
/-- With positive weights and budget, every candidate allocation
is positive and Cauchy-Schwarz is attained. -/
theorem optimal_allocation_attains [Nonempty relationClass]
    (weight : relationClass → ℝ) (budget : ℝ)
    (positive_weight : ∀ s, 0 < weight s)
    (positive_budget : 0 < budget) :
    (∀ s, 0 < optimalAllocation weight budget s) ∧
      allocationVariance weight (optimalAllocation weight budget) =
        (∑ s, weight s) ^ 2 / budget := by
  have total_positive : 0 < ∑ s, weight s :=
    Finset.sum_pos (fun s _ => positive_weight s) Finset.univ_nonempty
  constructor
  · intro s
    exact div_pos (mul_pos positive_budget (positive_weight s))
      total_positive
  · unfold allocationVariance optimalAllocation
    have term (s : relationClass) :
        weight s ^ 2 / (budget * weight s / ∑ t, weight t) =
          (∑ t, weight t) / budget * weight s := by
      have hw : weight s ≠ 0 := ne_of_gt (positive_weight s)
      have hb : budget ≠ 0 := ne_of_gt positive_budget
      have ht : (∑ t, weight t) ≠ 0 := ne_of_gt total_positive
      field_simp
    simp_rw [term]
    rw [← Finset.mul_sum]
    ring

omit [DecidableEq relationClass] in
/-- The proportional positive-weight allocation is globally optimal
among every positive allocation using the same continuous budget. -/
theorem continuous_allocation_optimal [Nonempty relationClass]
    (weight allocation : relationClass → ℝ) (budget : ℝ)
    (positive_weight : ∀ s, 0 < weight s)
    (positive_allocation : ∀ s, 0 < allocation s)
    (positive_budget : 0 < budget)
    (total : (∑ s, allocation s) = budget) :
    allocationVariance weight (optimalAllocation weight budget) =
        (∑ s, weight s) ^ 2 / budget ∧
      (∑ s, weight s) ^ 2 / budget ≤
        allocationVariance weight allocation := by
  refine ⟨(optimal_allocation_attains weight budget
    positive_weight positive_budget).2, ?_⟩
  rw [← total]
  exact continuous_allocation_lower_bound weight allocation positive_allocation

omit [DecidableEq relationClass] in
/-- The sharp lower bound also permits zero coefficient weights.
Only classes with positive weights need positive trial counts; zero
weight classes may receive zero or extra trials. -/
theorem continuous_allocation_support_lower_bound
    (weight allocation : relationClass → ℝ) (budget : ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weight s)
    (allocation_nonnegative : ∀ s, 0 ≤ allocation s)
    (allocation_positive_on_support :
      ∀ s, 0 < weight s → 0 < allocation s)
    (weight_positive_somewhere : ∃ s, 0 < weight s)
    (total : (∑ s, allocation s) = budget) :
    (∑ s, weight s) ^ 2 / budget ≤
      allocationVariance weight allocation := by
  classical
  let active := Finset.univ.filter (fun s => 0 < weight s)
  have weight_sum : (∑ s ∈ active, weight s) = ∑ s, weight s := by
    simp only [active, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : 0 < weight s
    · simp [hs]
    · have hz : weight s = 0 := le_antisymm (le_of_not_gt hs) (weight_nonnegative s)
      simp [hz]
  have variance_sum :
      (∑ s ∈ active, weight s ^ 2 / allocation s) =
        allocationVariance weight allocation := by
    simp only [active, Finset.sum_filter, allocationVariance]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : 0 < weight s
    · simp [hs]
    · have hz : weight s = 0 := le_antisymm (le_of_not_gt hs) (weight_nonnegative s)
      simp [hz]
  obtain ⟨witness, witness_positive⟩ := weight_positive_somewhere
  have active_nonempty : active.Nonempty := by
    refine ⟨witness, ?_⟩
    simp [active, witness_positive]
  have active_allocation_positive :
      0 < ∑ s ∈ active, allocation s := by
    apply Finset.sum_pos
    · intro s hs
      exact allocation_positive_on_support s
        (Finset.mem_filter.mp hs).2
    · exact active_nonempty
  have active_allocation_le_budget :
      (∑ s ∈ active, allocation s) ≤ budget := by
    rw [← total]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro s _ _
      exact allocation_nonnegative s
  have cauchy := Finset.sq_sum_div_le_sum_sq_div active weight
    (fun s hs => allocation_positive_on_support s
      (Finset.mem_filter.mp hs).2)
  rw [weight_sum, variance_sum] at cauchy
  exact (div_le_div_of_nonneg_left (sq_nonneg _)
    active_allocation_positive active_allocation_le_budget).trans cauchy

omit [DecidableEq relationClass] in
/-- The proportional allocation attains the support-aware bound,
assigning zero trials to zero-weight classes. -/
theorem optimal_allocation_attains_nonnegative
    (weight : relationClass → ℝ) (budget : ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weight s)
    (weight_total_positive : 0 < ∑ s, weight s)
    (budget_positive : 0 < budget) :
    (∀ s, 0 ≤ optimalAllocation weight budget s) ∧
      (∀ s, 0 < weight s → 0 < optimalAllocation weight budget s) ∧
      allocationVariance weight (optimalAllocation weight budget) =
        (∑ s, weight s) ^ 2 / budget := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact div_nonneg (mul_nonneg budget_positive.le
      (weight_nonnegative s)) weight_total_positive.le
  · intro s hs
    exact div_pos (mul_pos budget_positive hs) weight_total_positive
  · unfold allocationVariance optimalAllocation
    have term (s : relationClass) :
        weight s ^ 2 / (budget * weight s / ∑ t, weight t) =
          (∑ t, weight t) / budget * weight s := by
      by_cases hz : weight s = 0
      · simp [hz]
      · have hb : budget ≠ 0 := ne_of_gt budget_positive
        have ht : (∑ t, weight t) ≠ 0 := ne_of_gt weight_total_positive
        field_simp
    simp_rw [term]
    rw [← Finset.mul_sum]
    ring

omit [DecidableEq relationClass] in
/-- The proportional allocation is globally optimal even when some
coefficient-noise weights vanish. -/
theorem continuous_allocation_active_support_optimal
    (weight allocation : relationClass → ℝ) (budget : ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weight s)
    (allocation_nonnegative : ∀ s, 0 ≤ allocation s)
    (allocation_positive_on_support :
      ∀ s, 0 < weight s → 0 < allocation s)
    (weight_positive_somewhere : ∃ s, 0 < weight s)
    (weight_total_positive : 0 < ∑ s, weight s)
    (budget_positive : 0 < budget)
    (total : (∑ s, allocation s) = budget) :
    (∑ s, optimalAllocation weight budget s) = budget ∧
    allocationVariance weight (optimalAllocation weight budget) =
        (∑ s, weight s) ^ 2 / budget ∧
    (∑ s, weight s) ^ 2 / budget ≤
        allocationVariance weight allocation := by
  refine ⟨optimal_allocation_total weight budget
    (ne_of_gt weight_total_positive),
    (optimal_allocation_attains_nonnegative weight budget
      weight_nonnegative weight_total_positive budget_positive).2.2, ?_⟩
  exact continuous_allocation_support_lower_bound weight allocation budget
    weight_nonnegative allocation_nonnegative
    allocation_positive_on_support weight_positive_somewhere total

/-- The common-variance single-target optimum is the source's
expression in terms of the sharp contrast. -/
theorem root_equal_noise_optimum_via_max_contrast
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (sigma budget : ℝ) (budget_nonzero : budget ≠ 0) :
    (rootContrastNorm l * sigma) ^ 2 / budget =
      4 * sigma ^ 2 /
        (budget * rootMaxContrast l ^ 2) := by
  have norm_nonzero : rootContrastNorm l ≠ 0 :=
    ne_of_gt (root_contrast_norm_positive l selected_nonzero)
  unfold rootMaxContrast
  field_simp
  ring

/-- The source's coefficient-noise weight for a chosen sector. -/
noncomputable def rootNoiseWeight
    (l : Fin 5) (sigma : Fin 5 → ℝ) (s : Fin 5) : ℝ :=
  |rootContrastCoefficient l s| * sigma s

/-- With positive class noise scales, the exact printed inverse row
has at least one positive allocation weight and a positive total. -/
theorem root_noise_weight_positive
    (l : Fin 5) (sigma : Fin 5 → ℝ)
    (sigma_positive : ∀ s, 0 < sigma s) :
    (∀ s, 0 ≤ rootNoiseWeight l sigma s) ∧
    (∃ s, 0 < rootNoiseWeight l sigma s) ∧
    0 < ∑ s, rootNoiseWeight l sigma s := by
  have a0 : 0 < |rootContrastCoefficient l 0| := by
    fin_cases l <;>
      norm_num [rootContrastCoefficient, classInverseWeight,
        rootClassWeight, rootClassPopulation, rootClassCoefficient,
        rootSectorRank]
  have all_nonnegative (s : Fin 5) :
      0 ≤ rootNoiseWeight l sigma s :=
    mul_nonneg (abs_nonneg _) (sigma_positive s).le
  have witness : 0 < rootNoiseWeight l sigma 0 :=
    mul_pos a0 (sigma_positive 0)
  refine ⟨all_nonnegative, ⟨0, witness⟩, ?_⟩
  exact Finset.sum_pos' (fun s _ => all_nonnegative s)
    ⟨0, Finset.mem_univ 0, witness⟩

/-- For the exact five-class inverse row, the sharp continuous
allocation is the source's normalized coefficient-noise weight,
including zero-weight classes. -/
theorem root_stratified_continuous_optimum
    (l : Fin 5) (sigma allocation : Fin 5 → ℝ)
    (budget : ℝ)
    (sigma_positive : ∀ s, 0 < sigma s)
    (allocation_nonnegative : ∀ s, 0 ≤ allocation s)
    (allocation_positive_on_support :
      ∀ s, 0 < rootNoiseWeight l sigma s → 0 < allocation s)
    (budget_positive : 0 < budget)
    (total : (∑ s, allocation s) = budget) :
    (∑ s, optimalAllocation (rootNoiseWeight l sigma) budget s) = budget ∧
    allocationVariance (rootNoiseWeight l sigma)
        (optimalAllocation (rootNoiseWeight l sigma) budget) =
          (∑ s, |rootContrastCoefficient l s| * sigma s) ^ 2 / budget ∧
    (∑ s, |rootContrastCoefficient l s| * sigma s) ^ 2 / budget ≤
      ∑ s, rootContrastCoefficient l s ^ 2 * sigma s ^ 2 /
        allocation s := by
  obtain ⟨nonnegative, some, total_positive⟩ :=
    root_noise_weight_positive l sigma sigma_positive
  have core := continuous_allocation_active_support_optimal
    (rootNoiseWeight l sigma) allocation budget
    nonnegative allocation_nonnegative allocation_positive_on_support
    some total_positive budget_positive total
  simpa [rootNoiseWeight, allocationVariance, mul_pow, sq_abs] using core

/-- For the exact printed five-class table, population weights
diagonalize the inverse-row covariance pairing. -/
theorem root_population_covariance_pairing (l k : Fin 5) :
    (∑ s : Fin 5,
      rootContrastCoefficient l s * rootContrastCoefficient k s /
        rootClassWeight s) =
      if l = k then 1 / rootSectorRank l else 0 := by
  fin_cases l <;> fin_cases k <;>
    norm_num [rootContrastCoefficient, classInverseWeight,
      rootClassWeight, rootClassPopulation, rootSectorRank,
      rootClassCoefficient, Fin.sum_univ_five]

/-- For the exact five-class response table, any linear class-mean
estimator unbiased for every spectral vector is the inverse row. -/
theorem root_unbiased_linear_estimator_unique
    (l : Fin 5) (coefficient : Fin 5 → ℝ)
    (unbiased : ∀ spectral : Fin 5 → ℝ,
      (∑ s : Fin 5, coefficient s *
        classResponse rootClassCoefficient spectral s) = spectral l) :
    coefficient = rootContrastCoefficient l := by
  have moments (m : Fin 5) :
      (∑ s : Fin 5, coefficient s * rootClassCoefficient m s) =
        if m = l then 1 else 0 := by
    let basis : Fin 5 → ℝ := fun q => if q = m then 1 else 0
    have h := unbiased basis
    simpa [basis, classResponse, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_ite_eq', eq_comm] using h
  funext s
  calc
    coefficient s =
        ∑ m : Fin 5,
          (∑ t : Fin 5, coefficient t * rootClassCoefficient m t) *
            (rootClassWeight s * rootClassCoefficient m s /
              rootSectorRank m) :=
      (root_class_probabilities_from_moments coefficient s).symm
    _ = rootContrastCoefficient l s := by
      simp_rw [moments]
      simp [rootContrastCoefficient, classInverseWeight, eq_comm]

end Continuance.SourcePairFiltering
