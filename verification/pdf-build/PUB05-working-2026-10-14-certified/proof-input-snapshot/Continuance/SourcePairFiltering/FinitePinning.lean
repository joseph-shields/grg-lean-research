import Continuance.SourcePairFiltering.BalancedFilter
import Mathlib.Analysis.Matrix.Order

/-!
# PUB04 Proposition 6.1: finite-pinning algebra

This module begins with the spectral identity for fixed source profiles.
The concrete resolvent and strict positivity clauses are separate.
-/

namespace Continuance.SourcePairFiltering

variable {label sector : Type*}
variable [Fintype label] [DecidableEq label]
variable [Fintype sector] [DecidableEq sector]

/-- Orthogonal spectral projector kernels multiply coefficientwise. -/
theorem spectral_kernel_product
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (left right : sector → ℝ) :
    spectralKernel projectors left * spectralKernel projectors right =
      spectralKernel projectors (fun s => left s * right s) := by
  unfold spectralKernel
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_sum]
  simp only [smul_mul_smul]
  simp_rw [orthogonal]
  simp

/-- Fixed left and right profiles multiply each spectral coefficient
by the corresponding two profile factors. -/
theorem spectral_kernel_sandwich
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (left response right : sector → ℝ) :
    spectralKernel projectors left *
      spectralKernel projectors response *
        spectralKernel projectors right =
      spectralKernel projectors
        (fun s => left s * response s * right s) := by
  rw [spectral_kernel_product projectors orthogonal left response]
  exact spectral_kernel_product projectors orthogonal
    (fun s => left s * response s) right

/-- Any fixed filter that extracts one coefficient from every
spectral kernel continues to extract that same sector after the two
fixed source profiles; its amplitude is multiplied by both factors. -/
theorem fixed_profile_preserves_any_sector_filter
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (left response right : sector → ℝ)
    (selected : sector) (filter : Matrix label label ℝ → ℝ)
    (filter_extracts : ∀ coefficients : sector → ℝ,
      filter (spectralKernel projectors coefficients) =
        coefficients selected) :
    filter (spectralKernel projectors left *
      spectralKernel projectors response *
        spectralKernel projectors right) =
      left selected * response selected * right selected := by
  rw [spectral_kernel_sandwich projectors orthogonal left response right]
  exact filter_extracts _

/-- The source's entrywise-square finite-pinning profile, with the
common diagonal of G² as normalizer. -/
noncomputable def pinningProfile
    (resolvent : Matrix label label ℝ) (normalizer : ℝ) :
    Matrix label label ℝ :=
  normalizer⁻¹ • Matrix.hadamard resolvent resolvent

omit [Fintype label] [DecidableEq label] in
theorem pinning_profile_source_formula
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (i j : label) :
    pinningProfile resolvent normalizer i j =
      resolvent i j ^ 2 / normalizer := by
  simp [pinningProfile, Matrix.hadamard_apply, Matrix.smul_apply,
    smul_eq_mul, div_eq_mul_inv, pow_two]
  ring

omit [Fintype label] [DecidableEq label] in
/-- A relation-constant resolvent has a relation-constant pinning
profile, with the squared class values from the source formula. -/
theorem pinning_profile_relation_constant
    {relationClass : Type*} (relation : label → label → relationClass)
    (resolvent : Matrix label label ℝ) (classValue : relationClass → ℝ)
    (normalizer : ℝ)
    (constant : ∀ i j, resolvent i j = classValue (relation i j))
    (i j : label) :
    pinningProfile resolvent normalizer i j =
      classValue (relation i j) ^ 2 / normalizer := by
  rw [pinning_profile_source_formula, constant]

omit [Fintype label] [DecidableEq label] in
/-- Schur positivity makes the normalized squared-resolvent profile
strictly positive definite whenever the resolvent is. -/
theorem pinning_profile_posDef
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (resolvent_posDef : resolvent.PosDef)
    (normalizer_positive : 0 < normalizer) :
    (pinningProfile resolvent normalizer).PosDef := by
  unfold pinningProfile
  exact (resolvent_posDef.hadamard resolvent_posDef).smul
    (inv_pos.mpr normalizer_positive)

omit [DecidableEq label] in
/-- Symmetry, strict entry positivity and common G² diagonal give
the two stochastic marginals and unit total mass. -/
theorem pinning_profile_probability_properties [Nonempty label]
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (symmetric : resolvent.transpose = resolvent)
    (entry_positive : ∀ i j, 0 < resolvent i j)
    (normalizer_positive : 0 < normalizer)
    (diagonal_constant : ∀ i,
      (resolvent * resolvent) i i = normalizer) :
    (pinningProfile resolvent normalizer).transpose =
      pinningProfile resolvent normalizer ∧
    (∀ i j, 0 < pinningProfile resolvent normalizer i j) ∧
    (∀ i, (∑ j, pinningProfile resolvent normalizer i j) = 1) ∧
    (∀ j, (∑ i, pinningProfile resolvent normalizer i j) = 1) := by
  have q_symmetric : (pinningProfile resolvent normalizer).transpose =
      pinningProfile resolvent normalizer := by
    simp [pinningProfile, Matrix.transpose_smul,
      Matrix.transpose_hadamard, symmetric]
  have q_row (i : label) :
      (∑ j, pinningProfile resolvent normalizer i j) = 1 := by
    simp_rw [pinning_profile_source_formula]
    have squared_sum : (∑ j, resolvent i j ^ 2) = normalizer := by
      calc
        (∑ j, resolvent i j ^ 2) =
            (resolvent * resolvent) i i := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro j _
          have h : resolvent j i = resolvent i j := by
            have h' := congrArg
              (fun M : Matrix label label ℝ => M j i) symmetric
            simpa using h'.symm
          rw [h]
          ring
        _ = normalizer := diagonal_constant i
    rw [← Finset.sum_div, squared_sum]
    exact div_self (ne_of_gt normalizer_positive)
  refine ⟨q_symmetric, ?_, q_row, ?_⟩
  · intro i j
    rw [pinning_profile_source_formula]
    exact div_pos (sq_pos_of_pos (entry_positive i j))
      normalizer_positive
  · intro j
    have entry (i : label) :
        pinningProfile resolvent normalizer i j =
          pinningProfile resolvent normalizer j i := by
      have h := congrArg
        (fun M : Matrix label label ℝ => M i j) q_symmetric
      simpa using h.symm
    simp_rw [entry]
    exact q_row j

/-- Spectral resolvent associated with the manuscript's graph levels. -/
noncomputable def spectralResolvent
    (projectors : sector → Matrix label label ℝ)
    (eigenvalue : sector → ℝ) (depth : ℝ) :
    Matrix label label ℝ :=
  spectralKernel projectors (fun s => 1 / (eigenvalue s + depth))

/-- Squaring a finite spectral resolvent squares each eigenvalue
factor, under the orthogonal-projector identities. -/
theorem spectral_resolvent_square
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (eigenvalue : sector → ℝ) (depth : ℝ) :
    spectralResolvent projectors eigenvalue depth *
      spectralResolvent projectors eigenvalue depth =
    spectralKernel projectors
      (fun s => 1 / (eigenvalue s + depth) ^ 2) := by
  unfold spectralResolvent
  rw [spectral_kernel_product projectors orthogonal]
  congr 1
  funext s
  simp [one_div, pow_two, mul_inv_rev]

/-- Constant spectral-projector diagonals give the exact source
normalizer D_a=(1/N)∑_s d_s/(λ_s+a)². -/
theorem spectral_resolvent_square_diagonal [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (eigenvalue rank : sector → ℝ)
    (diagonal : ∀ s i,
      (projectors s) i i = rank s / (Fintype.card label : ℝ))
    (depth : ℝ) (i : label) :
    (spectralResolvent projectors eigenvalue depth *
      spectralResolvent projectors eigenvalue depth) i i =
      (1 / (Fintype.card label : ℝ)) *
        ∑ s, rank s / (eigenvalue s + depth) ^ 2 := by
  rw [spectral_resolvent_square projectors orthogonal]
  simp [spectralKernel, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, diagonal, Finset.mul_sum, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- If the spectral projectors are complete and every shifted level is
nonzero, the displayed spectral resolvent is a two-sided inverse of
the shifted spectral operator. -/
theorem spectral_resolvent_two_sided_inverse
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (complete : (∑ s, projectors s) = 1)
    (eigenvalue : sector → ℝ) (depth : ℝ)
    (shift_nonzero : ∀ s, eigenvalue s + depth ≠ 0) :
    spectralKernel projectors (fun s => eigenvalue s + depth) *
      spectralResolvent projectors eigenvalue depth = 1 ∧
    spectralResolvent projectors eigenvalue depth *
      spectralKernel projectors (fun s => eigenvalue s + depth) = 1 := by
  have ones : spectralKernel projectors (fun _ => 1) = 1 := by
    simpa [spectralKernel] using complete
  constructor
  · unfold spectralResolvent
    rw [spectral_kernel_product projectors orthogonal]
    have coefficients :
        (fun s : sector => (eigenvalue s + depth) *
          (1 / (eigenvalue s + depth))) = (fun _ => 1) := by
      funext s
      simp [shift_nonzero s]
    rw [coefficients]
    exact ones
  · unfold spectralResolvent
    rw [spectral_kernel_product projectors orthogonal]
    have coefficients :
        (fun s : sector => (1 / (eigenvalue s + depth)) *
          (eigenvalue s + depth)) = (fun _ => 1) := by
      funext s
      simp [shift_nonzero s]
    rw [coefficients]
    exact ones

omit [DecidableEq label] in
/-- A stochastic spectral profile has unit coefficient on the
constant projector. This is the source's h₀=1 clause when its
spectral expansion has been established. -/
theorem pinning_zero_sector_factor_one [Nonempty label]
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector : sector)
    (zero_entries : ∀ i j,
      (projectors zero_sector) i j = 1 / (Fintype.card label : ℝ))
    (coefficients : sector → ℝ)
    (profile : Matrix label label ℝ)
    (expansion : profile = spectralKernel projectors coefficients)
    (row_sum : ∀ i, (∑ j, profile i j) = 1)
    (i : label) :
    coefficients zero_sector = 1 := by
  have h := spectral_kernel_row_sum projectors coefficients
    orthogonal zero_sector zero_entries i
  rw [← expansion, row_sum i] at h
  exact h.symm

end Continuance.SourcePairFiltering
