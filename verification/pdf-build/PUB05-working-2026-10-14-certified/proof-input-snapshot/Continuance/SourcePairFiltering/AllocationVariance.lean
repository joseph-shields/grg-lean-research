import Continuance.SourcePairFiltering.Allocation
import Mathlib.Probability.Moments.Variance

/-!
# PUB04 Theorem 7.1: random class-mean variance

The class sample means are represented as square-integrable real
random variables. Their individual variances are explicit premises;
the finite-sample construction is a separate step.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory ProbabilityTheory

variable {relationClass outcome : Type*}
variable [Fintype relationClass] [MeasurableSpace outcome]

/-- Pairwise independent weighted class means have the source's
sum-of-class-variances expression. -/
theorem independent_weighted_class_variance
    (measure : Measure outcome)
    (classMean : relationClass → outcome → ℝ)
    (coefficient sigma allocation : relationClass → ℝ)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (weighted_independent :
      Set.Pairwise (↑(Finset.univ : Finset relationClass))
        (fun s t =>
          (fun ω => coefficient s * classMean s ω) ⟂ᵢ[measure]
            (fun ω => coefficient t * classMean t ω)))
    (class_variance : ∀ s,
      variance (classMean s) measure =
        sigma s ^ 2 / allocation s) :
    variance
        (∑ s, fun ω => coefficient s * classMean s ω) measure =
      ∑ s, coefficient s ^ 2 * sigma s ^ 2 / allocation s := by
  have weighted_integrable (s : relationClass) :
      MemLp (fun ω => coefficient s * classMean s ω) 2 measure :=
    (square_integrable s).const_mul (coefficient s)
  have sum_variance := IndepFun.variance_sum
    (s := Finset.univ)
    (fun s _ => weighted_integrable s) weighted_independent
  rw [sum_variance]
  apply Finset.sum_congr rfl
  intro s _
  rw [variance_const_mul, class_variance s]
  ring

/-- Independence of the unweighted class means suffices: scaling
each mean by its fixed inverse-row coefficient preserves it. -/
theorem independent_class_variance
    (measure : Measure outcome)
    (classMean : relationClass → outcome → ℝ)
    (coefficient sigma allocation : relationClass → ℝ)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (class_independent :
      Set.Pairwise (↑(Finset.univ : Finset relationClass))
        (fun s t => classMean s ⟂ᵢ[measure] classMean t))
    (class_variance : ∀ s,
      variance (classMean s) measure =
        sigma s ^ 2 / allocation s) :
    variance
        (∑ s, fun ω => coefficient s * classMean s ω) measure =
      ∑ s, coefficient s ^ 2 * sigma s ^ 2 / allocation s := by
  have weighted_independent :
      Set.Pairwise (↑(Finset.univ : Finset relationClass))
        (fun s t =>
          (fun ω => coefficient s * classMean s ω) ⟂ᵢ[measure]
            (fun ω => coefficient t * classMean t ω)) := by
    intro s hs t ht hst
    simpa only [Function.comp_def] using
      (class_independent hs ht hst).comp
        (measurable_const_mul (coefficient s))
        (measurable_const_mul (coefficient t))
  exact independent_weighted_class_variance measure classMean
    coefficient sigma allocation square_integrable
    weighted_independent class_variance

/-- The source's exact inverse row specializes the independent
class-mean variance formula. -/
theorem root_stratified_estimator_variance
    (measure : Measure outcome)
    (classMean : Fin 5 → outcome → ℝ)
    (sigma allocation : Fin 5 → ℝ)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (class_independent :
      Set.Pairwise (↑(Finset.univ : Finset (Fin 5)))
        (fun s t => classMean s ⟂ᵢ[measure] classMean t))
    (class_variance : ∀ s,
      variance (classMean s) measure =
        sigma s ^ 2 / allocation s)
    (l : Fin 5) :
    variance
        (∑ s : Fin 5,
          fun ω => rootContrastCoefficient l s * classMean s ω) measure =
      ∑ s : Fin 5,
        rootContrastCoefficient l s ^ 2 * sigma s ^ 2 / allocation s := by
  exact independent_class_variance measure classMean
    (rootContrastCoefficient l) sigma allocation
    square_integrable class_independent class_variance

/-- If each class mean has its declared spectral expectation, the
exact inverse-row estimator is unbiased for the selected sector. -/
theorem root_stratified_estimator_unbiased
    (measure : Measure outcome) [IsProbabilityMeasure measure]
    (classMean : Fin 5 → outcome → ℝ)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (spectral : Fin 5 → ℝ)
    (class_expectation : ∀ s,
      (∫ ω, classMean s ω ∂measure) =
        classResponse rootClassCoefficient spectral s)
    (l : Fin 5) :
    (∫ ω,
      ∑ s : Fin 5,
        rootContrastCoefficient l s * classMean s ω ∂measure) =
      spectral l := by
  rw [integral_finsetSum Finset.univ (fun s _ =>
    ((square_integrable s).const_mul
      (rootContrastCoefficient l s)).integrable (by simp))]
  simp_rw [integral_const_mul, class_expectation]
  simpa [rootContrastCoefficient] using
    root_class_inverse_recovers_coefficients spectral l

/-- Two linear estimators built from the same independent class
means have covariance only from matching classes. -/
theorem independent_class_covariance
    (measure : Measure outcome)
    [IsFiniteMeasure measure]
    (classMean : relationClass → outcome → ℝ)
    (left right sigma allocation : relationClass → ℝ)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (class_independent :
      Set.Pairwise (↑(Finset.univ : Finset relationClass))
        (fun s t => classMean s ⟂ᵢ[measure] classMean t))
    (class_variance : ∀ s,
      variance (classMean s) measure =
        sigma s ^ 2 / allocation s) :
    covariance
        (∑ s, fun ω => left s * classMean s ω)
        (∑ s, fun ω => right s * classMean s ω) measure =
      ∑ s, left s * right s * sigma s ^ 2 / allocation s := by
  have left_integrable (s : relationClass) :
      MemLp (fun ω => left s * classMean s ω) 2 measure :=
    (square_integrable s).const_mul (left s)
  have right_integrable (s : relationClass) :
      MemLp (fun ω => right s * classMean s ω) 2 measure :=
    (square_integrable s).const_mul (right s)
  rw [covariance_sum_sum left_integrable right_integrable]
  apply Finset.sum_congr rfl
  intro s _
  have inner :
      (∑ t, covariance
        (fun ω => left s * classMean s ω)
        (fun ω => right t * classMean t ω) measure) =
      covariance
        (fun ω => left s * classMean s ω)
        (fun ω => right s * classMean s ω) measure := by
    refine Finset.sum_eq_single_of_mem s (Finset.mem_univ s) ?_
    intro t _ hts
    rw [covariance_const_mul_left, covariance_const_mul_right]
    have independent := class_independent
      (Finset.mem_univ s) (Finset.mem_univ t) hts.symm
    rw [independent.covariance_eq_zero
      (square_integrable s) (square_integrable t)]
    ring
  rw [inner, covariance_const_mul_left, covariance_const_mul_right,
    covariance_self (square_integrable s).aemeasurable, class_variance s]
  ring

/-- Under population allocation and equal independent class-mean
variances, the exact five-class inverse gives diagonal covariance. -/
theorem root_population_allocation_covariance
    (measure : Measure outcome) [IsFiniteMeasure measure]
    (classMean : Fin 5 → outcome → ℝ)
    (sigma budget : ℝ) (budget_positive : 0 < budget)
    (square_integrable : ∀ s, MemLp (classMean s) 2 measure)
    (class_independent :
      Set.Pairwise (↑(Finset.univ : Finset (Fin 5)))
        (fun s t => classMean s ⟂ᵢ[measure] classMean t))
    (class_variance : ∀ s,
      variance (classMean s) measure =
        sigma ^ 2 / (budget * rootClassWeight s))
    (l k : Fin 5) :
    covariance
        (∑ s : Fin 5, fun ω => rootContrastCoefficient l s * classMean s ω)
        (∑ s : Fin 5, fun ω => rootContrastCoefficient k s * classMean s ω)
        measure =
      if l = k then sigma ^ 2 / (budget * rootSectorRank l) else 0 := by
  rw [independent_class_covariance measure classMean
    (rootContrastCoefficient l) (rootContrastCoefficient k)
    (fun _ => sigma) (fun s => budget * rootClassWeight s)
    square_integrable class_independent class_variance]
  have budget_nonzero : budget ≠ 0 := ne_of_gt budget_positive
  have term (s : Fin 5) :
      rootContrastCoefficient l s * rootContrastCoefficient k s *
        sigma ^ 2 / (budget * rootClassWeight s) =
      sigma ^ 2 / budget *
        (rootContrastCoefficient l s * rootContrastCoefficient k s /
          rootClassWeight s) := by
    have weight_nonzero : rootClassWeight s ≠ 0 := by
      fin_cases s <;>
        norm_num [rootClassWeight, rootClassPopulation]
    field_simp
  simp_rw [term]
  rw [← Finset.mul_sum, root_population_covariance_pairing]
  split_ifs with h
  · ring
  · ring

/-- The elementary trial-count model behind each class-mean premise:
for a positive integer number of pairwise independent equal-variance
trials, the sample mean has variance sigma²/n. -/
theorem independent_sample_mean_variance
    {trialCount : ℕ} (trialCount_positive : 0 < trialCount)
    (measure : Measure outcome)
    (trial : Fin trialCount → outcome → ℝ)
    (sigma : ℝ)
    (square_integrable : ∀ i, MemLp (trial i) 2 measure)
    (independent :
      Set.Pairwise (↑(Finset.univ : Finset (Fin trialCount)))
        (fun i j => trial i ⟂ᵢ[measure] trial j))
    (trial_variance : ∀ i, variance (trial i) measure = sigma ^ 2) :
    variance
        (fun ω => (∑ i : Fin trialCount, trial i ω) /
          (trialCount : ℝ)) measure =
      sigma ^ 2 / (trialCount : ℝ) := by
  have trialCount_nonzero : (trialCount : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt trialCount_positive
  have sum_variance := IndepFun.variance_sum
    (s := Finset.univ) (fun i _ => square_integrable i) independent
  have variance_sum :
      variance (∑ i : Fin trialCount, trial i) measure =
        (trialCount : ℝ) * sigma ^ 2 := by
    rw [sum_variance]
    simp [trial_variance]
  calc
    variance
        (fun ω => (∑ i : Fin trialCount, trial i ω) /
          (trialCount : ℝ)) measure =
        variance
          (fun ω => (1 / (trialCount : ℝ)) *
            (∑ i : Fin trialCount, trial i ω)) measure := by
      congr 1
      funext ω
      ring
    _ = (1 / (trialCount : ℝ)) ^ 2 *
        variance (∑ i : Fin trialCount, trial i) measure := by
      simpa only [Finset.sum_apply] using
        variance_const_mul (1 / (trialCount : ℝ))
          (∑ i : Fin trialCount, trial i) measure
    _ = sigma ^ 2 / (trialCount : ℝ) := by
      rw [variance_sum]
      field_simp

end Continuance.SourcePairFiltering
