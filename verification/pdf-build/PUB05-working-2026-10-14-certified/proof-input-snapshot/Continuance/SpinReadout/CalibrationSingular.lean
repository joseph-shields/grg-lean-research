import Continuance.SpinReadout.CalibrationPhysical
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# PUB05 Theorem 7.1: exact least-singular-value bridge

The least singular value is defined as the infimum of the output norm
over unit input vectors. Compactness of the Euclidean unit sphere and
the exact source inverse prove that this equals the reciprocal inverse
operator norm. The same definition gives the source's perturbation bound.
-/

namespace Continuance.SpinReadout
open scoped ComplexOrder

private abbrev E := EuclideanSpace ℝ (Fin 15)

/-- The exact inverse attains its operator norm on the compact unit sphere. -/
theorem source_inverse_norm_attained :
    ∃ y : E, ‖y‖ = 1 ∧ ‖sourceInverseOperator y‖ = ‖sourceInverseOperator‖ := by
  have hsph : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨y, hy, hmax⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn hsph
      ((continuous_norm.comp sourceInverseOperator.continuous).continuousOn)
  have hyunit : ‖y‖ = 1 := by simpa using hy
  refine ⟨y, hyunit, le_antisymm ?_ ?_⟩
  · simpa [hyunit] using sourceInverseOperator.le_opNorm y
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) 
    intro z hz
    exact (isMaxOn_iff.mp hmax) z (by simpa using hz)


/-- The conventional minimum gain of the exact source measurement map. -/
noncomputable def sourceLeastSingularValue : ℝ :=
  sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = ‖sourceReadoutOperator x‖}

/-- The exact inverse has positive operator norm. -/
theorem source_inverse_norm_pos : 0 < ‖sourceInverseOperator‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  have h := source_inverse_operator_left
  rw [hzero, zero_mul] at h
  exact one_ne_zero h.symm

/-- The source matrix's least singular value equals the reciprocal norm
of its checked inverse. -/
theorem source_least_singular_eq_inv_norm :
    sourceLeastSingularValue = (‖sourceInverseOperator‖)⁻¹ := by
  obtain ⟨y, hy, hKy⟩ := source_inverse_norm_attained
  have hKpos := source_inverse_norm_pos
  let x : E := (‖sourceInverseOperator‖)⁻¹ • sourceInverseOperator y
  have hMK : sourceReadoutOperator (sourceInverseOperator y) = y := by
    have h := congrArg (fun T : E →L[ℝ] E => T y) source_inverse_operator_right
    simpa using h
  have hx : ‖x‖ = 1 := by
    simp [x, norm_smul, hKy, inv_mul_cancel₀ hKpos.ne']
  have hMx : ‖sourceReadoutOperator x‖ = (‖sourceInverseOperator‖)⁻¹ := by
    simp [x, map_smul, hMK, hy, norm_smul]
  have hnonempty : {r : ℝ | ∃ z : E, ‖z‖ = 1 ∧ r = ‖sourceReadoutOperator z‖}.Nonempty :=
    ⟨‖sourceReadoutOperator x‖, x, hx, rfl⟩
  have hbelow : BddBelow {r : ℝ | ∃ z : E, ‖z‖ = 1 ∧ r = ‖sourceReadoutOperator z‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨z, hz, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · exact (csInf_le hbelow ⟨x, hx, hMx.symm⟩)
  · apply le_csInf hnonempty
    rintro r ⟨z, hz, rfl⟩
    have h := congrArg (fun T : E →L[ℝ] E => T z) source_inverse_operator_left
    have hKM : sourceInverseOperator (sourceReadoutOperator z) = z := by
      simpa using h
    have hb := sourceInverseOperator.le_opNorm (sourceReadoutOperator z)
    rw [hKM, hz] at hb
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hKpos).mpr (by nlinarith [hb])


/-- The same minimum-gain definition for a calibrated perturbation. -/
noncomputable def sourcePerturbedLeastSingularValue
    (D : E →L[ℝ] E) : ℝ :=
  sInf {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧
    r = ‖(sourceReadoutOperator + D) x‖}

/-- A control perturbation can reduce minimum gain by at most its
Euclidean operator norm. -/
theorem source_perturbed_least_singular_lower
    (D : E →L[ℝ] E) :
    sourceLeastSingularValue - ‖D‖ ≤
      sourcePerturbedLeastSingularValue D := by
  have hsph : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hnonempty : {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧
      r = ‖(sourceReadoutOperator + D) x‖}.Nonempty := by
    obtain ⟨x, hx⟩ := hsph
    exact ⟨‖(sourceReadoutOperator + D) x‖, x, by simpa using hx, rfl⟩
  apply le_csInf hnonempty
  rintro r ⟨x, hx, rfl⟩
  have hnorm := perturbed_readout_coercivity D x
  rw [hx] at hnorm
  have hKpos := source_inverse_norm_pos
  rw [source_least_singular_eq_inv_norm, inv_eq_one_div]
  have hMx : (1 : ℝ) / ‖sourceInverseOperator‖ ≤
      ‖sourceReadoutOperator x‖ := by
    have h := congrArg (fun T : E →L[ℝ] E => T x) source_inverse_operator_left
    have hKM : sourceInverseOperator (sourceReadoutOperator x) = x := by simpa using h
    have hb := sourceInverseOperator.le_opNorm (sourceReadoutOperator x)
    rw [hKM, hx] at hb
    exact (div_le_iff₀ hKpos).mpr (by nlinarith [hb])
  have hDx : ‖D x‖ ≤ ‖D‖ := by
    have h := D.le_opNorm x
    rwa [hx, mul_one] at h
  have htri : ‖sourceReadoutOperator x‖ ≤
      ‖(sourceReadoutOperator + D) x‖ + ‖D x‖ := by
    calc
      ‖sourceReadoutOperator x‖ =
        ‖(sourceReadoutOperator + D) x - D x‖ := by
          simp
      _ ≤ _ := norm_sub_le _ _
  linarith


/-- The source's singular-value threshold is exactly the inverse norm
criterion used in the algebraic calibration proof. -/
theorem source_control_threshold_iff (D : E →L[ℝ] E) :
    ‖D‖ < sourceLeastSingularValue ↔
      ‖sourceInverseOperator‖ * ‖D‖ < 1 := by
  rw [source_least_singular_eq_inv_norm]
  have hp := source_inverse_norm_pos
  constructor
  · intro hd
    have h := mul_lt_mul_of_pos_left hd hp
    simpa [mul_comm, hp.ne'] using h
  · intro hd
    rw [inv_eq_one_div]
    exact (lt_div_iff₀ hp).mpr (by nlinarith [hd])

/-- Below the source's printed threshold, the actual calibrated map
remains invertible in the fifteen-dimensional readout space. -/
theorem source_perturbed_bijective (D : E →L[ℝ] E)
    (small : ‖D‖ < sourceLeastSingularValue) :
    Function.Bijective (sourceReadoutOperator + D) :=
  perturbed_readout_bijective D ((source_control_threshold_iff D).mp small)


/-- The calibrated noise-only estimate with the printed denominator
`s_min(M) - norm(D)`. -/
theorem calibrated_readout_error_singular
    (D : E →L[ℝ] E) (small : ‖D‖ < sourceLeastSingularValue)
    (v estimate e : E)
    (measurement : (sourceReadoutOperator + D) estimate =
      (sourceReadoutOperator + D) v + e) :
    ‖estimate - v‖ ≤ ‖e‖ / (sourceLeastSingularValue - ‖D‖) := by
  have hsmall := (source_control_threshold_iff D).mp small
  have h := calibrated_readout_error_bound D hsmall v estimate e measurement
  have hK := source_inverse_norm_pos
  have hden : 0 < sourceLeastSingularValue - ‖D‖ := sub_pos.mpr small
  calc
    ‖estimate - v‖ ≤
      (‖sourceInverseOperator‖ * ‖e‖) /
        (1 - ‖sourceInverseOperator‖ * ‖D‖) := h
    _ = ‖e‖ / (sourceLeastSingularValue - ‖D‖) := by
      rw [source_least_singular_eq_inv_norm] at hden ⊢
      field_simp


/-- The physical nominal coordinate error estimate with the printed
least-singular-value denominator. -/
theorem physical_nominal_readout_error_singular
    (ρ : PairOperator) (hρ : ρ.PosSemidef)
    (htr : Matrix.trace ρ = 1) (e : E) (D : E →L[ℝ] E) :
    let v : E := WithLp.toLp 2
      (sourceStateCoordinates (firstBlochOf ρ, secondBlochOf ρ,
        correlationBlochOf ρ))
    ‖sourceInverseOperator ((sourceReadoutOperator + D) v + e) - v‖ ≤
      (‖e‖ + Real.sqrt 3 * ‖D‖) / sourceLeastSingularValue := by
  have h := physical_nominal_readout_error_bound ρ hρ htr e D
  calc
    _ ≤ ‖sourceInverseOperator‖ * (‖e‖ + Real.sqrt 3 * ‖D‖) := h
    _ = (‖e‖ + Real.sqrt 3 * ‖D‖) / sourceLeastSingularValue := by
      rw [source_least_singular_eq_inv_norm]
      field_simp

end Continuance.SpinReadout
