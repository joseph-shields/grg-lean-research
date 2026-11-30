import Continuance.SpinReadout.AllocationShots
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# PUB05 confidence: the finite shot law as a probability measure

The probability mass function uses exactly the previously checked binary
and product masses. Its integral equals finiteShotExpectation, and its
measure equals the product of the one-shot measures. The shot coordinates
and centered coordinates are therefore independent. Mathlib's checked
bounded-variable Hoeffding lemma gives sub-Gaussian parameter one for each
centered binary shot, using the derived integral mean and actual [-1,1] bound.
-/

namespace Continuance.SpinReadout
open MeasureTheory ProbabilityTheory

noncomputable def binaryShotPMF (y : ℝ) (hy : |y| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (binaryMass y b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => binary_mass_nonneg y hy b)]
    rw [binary_mass_sum]
    simp)

noncomputable def jointShotPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) : PMF (ι → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (jointBinaryMass y ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => joint_binary_mass_nonneg y hy ω)]
    rw [joint_binary_mass_sum]
    simp)

theorem joint_shot_probability_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    (jointShotPMF y hy).toMeasure =
      Measure.pi (fun i => (binaryShotPMF (y i) (hy i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro ω
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton]
  simp only [jointShotPMF, binaryShotPMF, PMF.ofFintype_apply, jointBinaryMass]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => binary_mass_nonneg (y i) (hy i) (ω i))

theorem joint_shot_integral_eq_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (f : (ι → Bool) → ℝ) :
    (∫ ω, f ω ∂(jointShotPMF y hy).toMeasure) = finiteShotExpectation y f := by
  rw [PMF.integral_eq_sum]
  simp only [jointShotPMF, PMF.ofFintype_apply, finiteShotExpectation, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [ENNReal.toReal_ofReal (joint_binary_mass_nonneg y hy ω)]

theorem joint_shot_coordinate_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (i : ι) :
    (∫ ω, binaryValue (ω i) ∂(jointShotPMF y hy).toMeasure) = y i := by
  rw [joint_shot_integral_eq_expectation]
  exact finite_shot_coordinate_mean y i

theorem joint_shot_coordinates_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    iIndepFun (fun i (ω : ι → Bool) => binaryValue (ω i)) (jointShotPMF y hy).toMeasure := by
  rw [joint_shot_probability_eq_pi]
  exact iIndepFun_pi (fun i => Measurable.of_discrete.aemeasurable)

theorem joint_shot_centered_coordinates_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    iIndepFun (fun i (ω : ι → Bool) => binaryValue (ω i) - y i)
      (jointShotPMF y hy).toMeasure := by
  rw [joint_shot_probability_eq_pi]
  exact iIndepFun_pi (X := fun i (b : Bool) => binaryValue b - y i)
    (fun i => Measurable.of_discrete.aemeasurable)

theorem joint_shot_coordinate_subgaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) (i : ι) :
    HasSubgaussianMGF (fun ω : ι → Bool => binaryValue (ω i) - y i) 1
      (jointShotPMF y hy).toMeasure := by
  have hb : ∀ᵐ ω ∂(jointShotPMF y hy).toMeasure, binaryValue (ω i) ∈ Set.Icc (-1 : ℝ) 1 := by
    apply ae_of_all
    intro ω
    cases h : ω i <;> norm_num [binaryValue, h]
  have hm : AEMeasurable (fun ω : ι → Bool => binaryValue (ω i))
      (jointShotPMF y hy).toMeasure := Measurable.of_discrete.aemeasurable
  have h := hasSubgaussianMGF_of_mem_Icc hm hb
  rw [joint_shot_coordinate_mean y hy i] at h
  have htwo : ‖(1 : ℝ) - (-1)‖₊ = (2 : NNReal) := by
    apply NNReal.eq
    norm_num
  rw [htwo] at h
  norm_num at h
  exact h

end Continuance.SpinReadout
