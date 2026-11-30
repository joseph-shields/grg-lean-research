import Continuance.SpinReadout.Consistency

/-!
# PUB05 Proposition 8.1: finite residual covariance

Finite expectation defines both observation means and covariance. Expanding
the actual residual linear map proves its covariance is `C Σ Cᵀ`. The
eighteen-configuration independent binary-shot experiment has a normalized,
nonnegative law on all physical states and an unbiased zero-mean residual.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

noncomputable def finiteVectorMean {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (z : (ι → Bool) → κ → ℝ) : κ → ℝ :=
  fun i => finiteShotExpectation y (fun ω => z ω i)

noncomputable def finiteVectorCovariance {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (z : (ι → Bool) → κ → ℝ) : Matrix κ κ ℝ :=
  fun i j => finiteShotExpectation y (fun ω =>
    (z ω i - finiteVectorMean y z i) * (z ω j - finiteVectorMean y z j))

theorem source_residual_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (z : (ι → Bool) → ExtendedMeanIndex → ℝ) :
    finiteVectorMean y (fun ω => sourceResidualMap (z ω)) =
      sourceResidualMap (finiteVectorMean y z) := by
  classical
  funext j
  simp only [finiteVectorMean, sourceResidualMap, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct]
  rw [finite_shot_expectation_sum]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = finiteShotExpectation y (fun ω => z ω i * sourceResidualMatrix j i) := by
      congr 1
      funext ω
      ring
    _ = _ := by
      rw [finite_shot_expectation_mul_const]
      ring

theorem source_residual_centered (u v : ExtendedMeanIndex → ℝ) (j : Fin 3) :
    sourceResidualMap u j - sourceResidualMap v j =
      ∑ i : ExtendedMeanIndex, sourceResidualMatrix j i * (u i - v i) := by
  simp [sourceResidualMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    mul_sub, Finset.sum_sub_distrib]

theorem source_residual_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (z : (ι → Bool) → ExtendedMeanIndex → ℝ) :
    finiteVectorCovariance y (fun ω => sourceResidualMap (z ω)) =
      sourceResidualMatrix * finiteVectorCovariance y z * sourceResidualMatrix.transpose := by
  classical
  funext j k
  change finiteShotExpectation y (fun ω =>
    (sourceResidualMap (z ω) j - finiteVectorMean y (fun ω => sourceResidualMap (z ω)) j) *
    (sourceResidualMap (z ω) k - finiteVectorMean y (fun ω => sourceResidualMap (z ω)) k)) =
      (sourceResidualMatrix * finiteVectorCovariance y z * sourceResidualMatrix.transpose) j k
  rw [source_residual_mean]
  simp_rw [source_residual_centered]
  have hfactor (i l : ExtendedMeanIndex) :
      finiteShotExpectation y (fun ω =>
        (sourceResidualMatrix j i * (z ω i - finiteVectorMean y z i)) *
        (sourceResidualMatrix k l * (z ω l - finiteVectorMean y z l))) =
      finiteShotExpectation y (fun ω =>
        (z ω i - finiteVectorMean y z i) * (z ω l - finiteVectorMean y z l)) *
        (sourceResidualMatrix j i * sourceResidualMatrix k l) := by
    rw [← finite_shot_expectation_mul_const]
    congr 1
    funext ω
    ring
  rw [finite_shot_expectation_mul_sums]
  simp_rw [hfactor]
  have hmatrix (C : Matrix (Fin 3) ExtendedMeanIndex ℝ)
      (S : Matrix ExtendedMeanIndex ExtendedMeanIndex ℝ) :
      (C * S * C.transpose) j k =
        ∑ l : ExtendedMeanIndex, ∑ i : ExtendedMeanIndex, C j i * S i l * C k l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [hmatrix]
  simp only [finiteVectorCovariance]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro i hi
  ring

abbrev sourceExtendedShotIndex (n : ExtendedMeanIndex → ℕ) :=
  (i : ExtendedMeanIndex) × Fin (n i)

noncomputable def sourceExtendedShotMeans (n : ExtendedMeanIndex → ℕ)
    (ω : sourceExtendedShotIndex n → Bool) (i : ExtendedMeanIndex) : ℝ :=
  (∑ j : Fin (n i), binaryValue (ω ⟨i,j⟩)) / (n i : ℝ)

theorem source_extended_shot_means_unbiased (n : ExtendedMeanIndex → ℕ)
    (hn : ∀ i, 0 < n i) (y : ExtendedMeanIndex → ℝ) :
    finiteVectorMean (fun s : sourceExtendedShotIndex n => y s.1)
      (sourceExtendedShotMeans n) = y := by
  classical
  funext i
  unfold finiteVectorMean sourceExtendedShotMeans
  rw [finite_shot_expectation_div, finite_shot_expectation_sum]
  simp_rw [finite_shot_coordinate_mean]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hn i))
  exact mul_div_cancel_left₀ (y i) hni

theorem physical_source_extended_mean_bound (ρ : PairOperator)
    (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) (i : ExtendedMeanIndex) :
    |physicalSourceExtended ρ i| ≤ 1 := by
  cases i with
  | inl j => exact physical_source_schedule_mean_bound ρ hρ htr j
  | inr j =>
    have hY := physical_prepared_history_mean_bound quarterSpinY
      quarter_spin_y_unitary ρ hρ htr
    have hZ := physical_prepared_history_mean_bound quarterSpinZ
      quarter_spin_z_unitary ρ hρ htr
    fin_cases j <;> simp [physicalSourceExtended, physicalSourceExtras, hY, hZ]

theorem source_extended_model_means_bound (v : EuclideanSpace ℝ (Fin 15))
    (hv : v ∈ physicalCoordinateSet) (i : ExtendedMeanIndex) :
    |sourceExtendedMap v.ofLp i| ≤ 1 := by
  have hs := physical_source_extended_eq (sourceCoordinateState v.ofLp)
    hv (source_coordinate_state_trace_one v.ofLp)
  rw [source_coordinate_state_coordinates] at hs
  rw [← hs]
  exact physical_source_extended_mean_bound (sourceCoordinateState v.ofLp)
    hv (source_coordinate_state_trace_one v.ofLp) i

theorem source_extended_physical_shot_law (n : ExtendedMeanIndex → ℕ)
    (v : EuclideanSpace ℝ (Fin 15)) (hv : v ∈ physicalCoordinateSet) :
    (∑ ω : sourceExtendedShotIndex n → Bool,
      jointBinaryMass (fun s => sourceExtendedMap v.ofLp s.1) ω) = 1 ∧
    ∀ ω : sourceExtendedShotIndex n → Bool,
      0 ≤ jointBinaryMass (fun s => sourceExtendedMap v.ofLp s.1) ω := by
  refine ⟨joint_binary_mass_sum _, ?_⟩
  intro ω
  apply joint_binary_mass_nonneg
    (fun s : sourceExtendedShotIndex n => sourceExtendedMap v.ofLp s.1)
  intro s
  exact source_extended_model_means_bound v hv s.1

theorem source_extended_shot_residual_mean_zero (n : ExtendedMeanIndex → ℕ)
    (hn : ∀ i, 0 < n i) (v : Fin 15 → ℝ) :
    finiteVectorMean (fun s : sourceExtendedShotIndex n => sourceExtendedMap v s.1)
      (fun ω => sourceResidualMap (sourceExtendedShotMeans n ω)) = 0 := by
  rw [source_residual_mean, source_extended_shot_means_unbiased n hn,
    source_residual_model_zero]

theorem source_extended_shot_residual_covariance (n : ExtendedMeanIndex → ℕ)
    (v : Fin 15 → ℝ) :
    finiteVectorCovariance (fun s : sourceExtendedShotIndex n => sourceExtendedMap v s.1)
      (fun ω => sourceResidualMap (sourceExtendedShotMeans n ω)) =
    sourceResidualMatrix *
      finiteVectorCovariance (fun s : sourceExtendedShotIndex n => sourceExtendedMap v s.1)
        (sourceExtendedShotMeans n) * sourceResidualMatrix.transpose :=
  source_residual_covariance _ _

theorem source_complete_consistency_theorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ExtendedMeanIndex → ℝ) (y : ι → ℝ)
    (Z : (ι → Bool) → ExtendedMeanIndex → ℝ) :
    Module.finrank ℝ (LinearMap.range sourceResidualMap) = 3 ∧
    LinearMap.ker sourceResidualMap = LinearMap.range sourceExtendedMap ∧
    (sourceResidualMap z = 0 ↔ ∃ v : Fin 15 → ℝ, sourceExtendedMap v = z) ∧
    ((∃ ρ : PairOperator, ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      physicalSourceExtended ρ = z) ↔ sourceResidualMap z = 0 ∧
      (sourceCoordinateState (sourceInverseR.mulVec (z ∘ Sum.inl))).PosSemidef) ∧
    finiteVectorCovariance y (fun ω => sourceResidualMap (Z ω)) =
      sourceResidualMatrix * finiteVectorCovariance y Z * sourceResidualMatrix.transpose := by
  exact ⟨source_residual_rank_three, source_residual_kernel_eq_range,
    source_residual_zero_iff z, source_physical_consistency_iff z,
    source_residual_covariance y Z⟩

end Continuance.SpinReadout
