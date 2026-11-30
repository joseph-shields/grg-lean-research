import Continuance.SpinReadout.DensityTrace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
# PUB05 Proposition 3.1: positive hidden-direction witnesses

The real symmetric correlation sector is physically realizable near
the maximally mixed state. This module builds the positivity proof from
the Hermitian Pauli pair involutions.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

theorem one_add_hermitian_involution_posSemidef
    (P : PairOperator) (hP : P.IsHermitian) (hsq : P * P = 1) :
    ((1 : PairOperator) + P).PosSemidef := by
  have hself : ((1 : PairOperator) + P).conjTranspose = 1 + P := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hP.eq]
  have hfactor : ((1 : PairOperator) + P).conjTranspose * (1 + P) =
      (2 : ℂ) • (1 + P) := by
    rw [hself]
    simp only [add_mul, mul_add, one_mul, mul_one, hsq]
    module
  have hbase := Matrix.posSemidef_conjTranspose_mul_self ((1 : PairOperator) + P)
  have hhalf : ((1 / 2 : ℝ) •
      (((1 : PairOperator) + P).conjTranspose * (1 + P))).PosSemidef :=
    hbase.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hfactor] at hhalf
  have hscaled : ((1 / 2 : ℝ) • ((2 : ℂ) • ((1 : PairOperator) + P))) =
      1 + P := by
    ext r c
    simp [Matrix.smul_apply]
  rw [hscaled] at hhalf
  exact hhalf

/-- Both sign choices of an involutory Pauli pair give positive
semidefinite matrices. -/
theorem one_add_pair_pauli_posSemidef (i j : Fin 3) :
    ((1 : PairOperator) + pairPauli i j).PosSemidef :=
  one_add_hermitian_involution_posSemidef (pairPauli i j)
    (pair_pauli_isHermitian i j) (pair_pauli_square i j)

theorem one_sub_pair_pauli_posSemidef (i j : Fin 3) :
    ((1 : PairOperator) - pairPauli i j).PosSemidef := by
  have hsq : (-pairPauli i j) * (-pairPauli i j) = 1 := by
    simpa using pair_pauli_square i j
  simpa [sub_eq_add_neg] using
    one_add_hermitian_involution_posSemidef (-pairPauli i j)
      (pair_pauli_isHermitian i j).neg hsq

/-- A coefficient between zero and one gives a positive mixture of
the identity and the corresponding Pauli-pair projection. -/
theorem one_add_scaled_pair_pauli_posSemidef
    (i j : Fin 3) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((1 : PairOperator) + (ε : ℂ) • pairPauli i j).PosSemidef := by
  have hmix : (((1 - ε : ℝ) • (1 : PairOperator)) +
      ε • ((1 : PairOperator) + pairPauli i j)).PosSemidef :=
    (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ 1 - ε)).add
      ((one_add_pair_pauli_posSemidef i j).smul hε0)
  have heq : ((1 - ε : ℝ) • (1 : PairOperator)) +
      ε • ((1 : PairOperator) + pairPauli i j) =
        1 + (ε : ℂ) • pairPauli i j := by
    ext r c
    simp [Matrix.smul_apply, smul_add]
    ring
  rwa [heq] at hmix

theorem one_sub_scaled_pair_pauli_posSemidef
    (i j : Fin 3) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((1 : PairOperator) - (ε : ℂ) • pairPauli i j).PosSemidef := by
  have hmix : (((1 - ε : ℝ) • (1 : PairOperator)) +
      ε • ((1 : PairOperator) - pairPauli i j)).PosSemidef :=
    (Matrix.PosSemidef.one.smul (by linarith : 0 ≤ 1 - ε)).add
      ((one_sub_pair_pauli_posSemidef i j).smul hε0)
  have heq : ((1 - ε : ℝ) • (1 : PairOperator)) +
      ε • ((1 : PairOperator) - pairPauli i j) =
        1 - (ε : ℂ) • pairPauli i j := by
    ext r c
    simp [Matrix.smul_apply, smul_sub]
    ring
  rwa [heq] at hmix

/-- A signed coefficient of magnitude at most one still gives a
positive semidefinite perturbation. -/
theorem one_add_bounded_pair_pauli_posSemidef
    (i j : Fin 3) (c : ℝ) (hc : |c| ≤ 1) :
    ((1 : PairOperator) + (c : ℂ) • pairPauli i j).PosSemidef := by
  rcases abs_le.mp hc with ⟨hlo, hhi⟩
  by_cases h : 0 ≤ c
  · exact one_add_scaled_pair_pauli_posSemidef i j c h hhi
  · have hneg0 : 0 ≤ -c := by linarith
    have hneg1 : -c ≤ 1 := by linarith
    simpa using one_sub_scaled_pair_pauli_posSemidef i j (-c) hneg0 hneg1

/-- The average of all nine bounded Pauli-pair perturbations is
positive semidefinite. It is the algebraic building block for an
arbitrary symmetric correlation direction. -/
noncomputable def pauliPairAverage
    (c : Fin 3 × Fin 3 → ℝ) : PairOperator :=
  ((1 / 9 : ℝ) •
    ∑ p : Fin 3 × Fin 3,
      ((1 : PairOperator) + (c p : ℂ) • pairPauli p.1 p.2))

theorem pauli_pair_average_posSemidef
    (c : Fin 3 × Fin 3 → ℝ) (hc : ∀ p, |c p| ≤ 1) :
    (pauliPairAverage c).PosSemidef := by
  unfold pauliPairAverage
  apply Matrix.PosSemidef.smul
    (Matrix.posSemidef_sum Finset.univ ?_)
    (by norm_num : (0 : ℝ) ≤ 1 / 9)
  intro p hp
  exact one_add_bounded_pair_pauli_posSemidef p.1 p.2 (c p) (hc p)

/-- The nine-term average has an explicit identity coefficient. -/
theorem pauli_pair_average_eq_sum (c : Fin 3 × Fin 3 → ℝ) :
    pauliPairAverage c =
      (1 : PairOperator) + ((1 / 9 : ℝ) •
        ∑ p : Fin 3 × Fin 3, (c p : ℂ) • pairPauli p.1 p.2) := by
  unfold pauliPairAverage
  rw [Finset.sum_add_distrib, smul_add]
  have hone : ((1 / 9 : ℝ) •
      ∑ p : Fin 3 × Fin 3, (1 : PairOperator)) = 1 := by
    have hsum : (∑ p : Fin 3 × Fin 3, (1 : PairOperator)) =
        (9 : ℝ) • (1 : PairOperator) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
      module
    rw [hsum, smul_smul]
    norm_num
  rw [hone]

/-- The positive average, after dividing by four, is the Bloch
matrix with zero marginals and correlation coefficients `c/9`. -/
theorem bloch_density_eq_pauli_pair_average (T : Correlation3) :
    blochDensity 0 0 T =
      (1 / 4 : ℝ) • pauliPairAverage
        (fun p => 9 * T p.1 p.2) := by
  rw [pauli_pair_average_eq_sum]
  unfold blochDensity
  simp only [firstBlochSum, secondBlochSum, Pi.zero_apply,
    Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
    ]
  unfold correlationBlochSum
  simp only [Fintype.sum_prod_type, smul_add]
  ext r s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply]
  simp only [smul_eq_mul]
  push_cast
  simp only [Complex.real_smul]
  norm_num
  simp only [Fin.sum_univ_three]
  ring

/-- Every sufficiently small real correlation matrix with zero
marginals gives a positive semidefinite unit-trace state. -/
theorem bloch_density_zero_marginals_posSemidef
    (T : Correlation3)
    (hT : ∀ i j, |9 * T i j| ≤ 1) :
    (blochDensity 0 0 T).PosSemidef := by
  rw [bloch_density_eq_pauli_pair_average]
  exact (pauli_pair_average_posSemidef
    (fun p => 9 * T p.1 p.2) (by intro p; exact hT p.1 p.2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- A concrete strictly positive scale makes any correlation direction
small enough for the nine-term positive average. -/
noncomputable def correlationWitnessScale (T : Correlation3) : ℝ :=
  1 / (9 * (1 + ∑ p : Fin 3 × Fin 3, |T p.1 p.2|))

theorem correlation_witness_scale_pos (T : Correlation3) :
    0 < correlationWitnessScale T := by
  unfold correlationWitnessScale
  apply one_div_pos.mpr
  have hsum : 0 ≤ ∑ p : Fin 3 × Fin 3, |T p.1 p.2| :=
    Finset.sum_nonneg (by intro p hp; exact abs_nonneg _)
  positivity

theorem correlation_witness_scale_bound
    (T : Correlation3) (i j : Fin 3) :
    |9 * (correlationWitnessScale T • T) i j| ≤ 1 := by
  let C : ℝ := ∑ p : Fin 3 × Fin 3, |T p.1 p.2|
  have hC : 0 ≤ C := Finset.sum_nonneg (by intro p hp; exact abs_nonneg _)
  have hterm : |T i j| ≤ C := by
    exact Finset.single_le_sum
      (fun p hp => abs_nonneg (T p.1 p.2)) (Finset.mem_univ (i,j))
  have hden : 0 < 1 + C := by linarith
  have hscale : correlationWitnessScale T = 1 / (9 * (1 + C)) := rfl
  rw [Matrix.smul_apply, hscale]
  simp only [smul_eq_mul]
  rw [abs_mul, abs_mul]
  have hfactor : |9| * |1 / (9 * (1 + C))| = 1 / (1 + C) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9),
      abs_of_pos (one_div_pos.mpr (by positivity))]
    field_simp
  rw [← mul_assoc, hfactor]
  calc
    (1 / (1 + C)) * |T i j| = |T i j| / (1 + C) := by ring
    _ ≤ 1 := (div_le_one hden).mpr (by linarith)

theorem scaled_correlation_density_posSemidef (T : Correlation3) :
    (blochDensity 0 0 (correlationWitnessScale T • T)).PosSemidef :=
  bloch_density_zero_marginals_posSemidef _
    (correlation_witness_scale_bound T)

/-- The Pauli-pair expectations recover every correlation entry,
so two distinct correlation arrays cannot define the same Bloch matrix. -/
theorem bloch_density_zero_marginals_injective
    (T₁ T₂ : Correlation3)
    (h : blochDensity 0 0 T₁ = blochDensity 0 0 T₂) :
    T₁ = T₂ := by
  ext i j
  have ht := congrArg
    (fun ρ : PairOperator => Matrix.trace (ρ * pairPauli i j)) h
  rw [bloch_density_pair_trace, bloch_density_pair_trace] at ht
  exact Complex.ofReal_injective ht

theorem scaled_correlation_ne_zero
    (T : Correlation3) (hT : T ≠ 0) :
    correlationWitnessScale T • T ≠ 0 := by
  exact smul_ne_zero (ne_of_gt (correlation_witness_scale_pos T)) hT

/-- Every nonzero symmetric correlation direction occurs between
two distinct physical states whose first-spin matrix traces agree
at every free phase. The first state is maximally mixed. -/
theorem symmetric_hidden_direction_has_physical_witnesses
    (T : Correlation3) (hSym : T.transpose = T) (hT : T ≠ 0) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      ∀ phase : ℝ, ∀ i : Fin 3,
        Matrix.trace (ρ₀ *
          ((swapEvolution (phase / 2)).conjTranspose *
            firstSlot (pauliAt i) * swapEvolution (phase / 2))) =
        Matrix.trace (ρ₁ *
          ((swapEvolution (phase / 2)).conjTranspose *
            firstSlot (pauliAt i) * swapEvolution (phase / 2))) := by
  let ε := correlationWitnessScale T
  let Tε : Correlation3 := ε • T
  have hSymScaled : Tε.transpose = Tε := by
    simp [Tε, Matrix.transpose_smul, hSym]
  have hrecord0 : orientedCorrelation (0 : Correlation3) = 0 :=
    (oriented_correlation_zero_iff_symmetric 0).2 (by simp)
  have hrecord1 : orientedCorrelation Tε = 0 :=
    (oriented_correlation_zero_iff_symmetric Tε).2 hSymScaled
  have hh : ∀ phase,
      freeHistory 0 0 0 phase = freeHistory 0 0 Tε phase :=
    (free_history_equal_iff 0 0 0 0 0 Tε).2
      ⟨rfl, rfl, hrecord0.trans hrecord1.symm⟩
  refine ⟨blochDensity 0 0 0, blochDensity 0 0 Tε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bloch_density_zero_marginals_posSemidef 0 (by simp)
  · exact scaled_correlation_density_posSemidef T
  · exact bloch_density_trace_one 0 0 0
  · exact bloch_density_trace_one 0 0 Tε
  · intro heq
    have hcorr := bloch_density_zero_marginals_injective 0 Tε heq
    exact (scaled_correlation_ne_zero T hT) hcorr.symm
  · intro phase i
    rw [bloch_density_evolved_trace_free_history,
      bloch_density_evolved_trace_free_history, hh phase]

end Continuance.SpinReadout
