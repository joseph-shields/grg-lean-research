import Continuance.SpinReadout.FiniteSchedule
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# PUB05 Theorem 7.1: deterministic calibration bounds

The finite-dimensional operator estimates here use the exact fifteen-row
measurement matrix checked in `FiniteSchedule`. The conversion from Bloch
coordinates to physical trace distance is recorded separately.
-/

namespace Continuance.SpinReadout

private abbrev ReadoutSpace := EuclideanSpace ℝ (Fin 15)

noncomputable def sourceReadoutOperator : ReadoutSpace →L[ℝ] ReadoutSpace :=
  Matrix.toEuclideanCLM (n := Fin 15) (𝕜 := ℝ) sourceMeasurementR

noncomputable def sourceInverseOperator : ReadoutSpace →L[ℝ] ReadoutSpace :=
  Matrix.toEuclideanCLM (n := Fin 15) (𝕜 := ℝ) sourceInverseR

theorem source_inverse_operator_left :
    sourceInverseOperator * sourceReadoutOperator = 1 := by
  unfold sourceInverseOperator sourceReadoutOperator
  rw [← map_mul, source_inverse_real_left, map_one]

theorem source_inverse_operator_right :
    sourceReadoutOperator * sourceInverseOperator = 1 := by
  unfold sourceInverseOperator sourceReadoutOperator
  rw [← map_mul]
  have h : sourceMeasurementR * sourceInverseR = 1 :=
    (mul_eq_one_comm).mpr source_inverse_real_left
  rw [h, map_one]

/-- Applying the nominal inverse to a perturbed experiment isolates exactly
the control error and the observation error. -/
theorem nominal_readout_error_identity
    (v e : ReadoutSpace)
    (D : ReadoutSpace →L[ℝ] ReadoutSpace) :
    sourceInverseOperator ((sourceReadoutOperator + D) v + e) - v =
      sourceInverseOperator (D v + e) := by
  have h := congrArg (fun T : ReadoutSpace →L[ℝ] ReadoutSpace => T v)
    source_inverse_operator_left
  simp only [ContinuousLinearMap.mul_apply] at h
  have hv : sourceInverseOperator (sourceReadoutOperator v) = v := by
    simpa using h
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.add_apply]
  rw [hv]
  abel

/-- The nominal inverse has an exact deterministic operator-norm bound for
the source's fifteen scalar means. -/
theorem nominal_readout_error_bound
    (v e : ReadoutSpace)
    (D : ReadoutSpace →L[ℝ] ReadoutSpace) :
    ‖sourceInverseOperator ((sourceReadoutOperator + D) v + e) - v‖ ≤
      ‖sourceInverseOperator‖ * (‖D‖ * ‖v‖ + ‖e‖) := by
  rw [nominal_readout_error_identity]
  calc
    ‖sourceInverseOperator (D v + e)‖ ≤
        ‖sourceInverseOperator‖ * ‖D v + e‖ :=
      sourceInverseOperator.le_opNorm _
    _ ≤ ‖sourceInverseOperator‖ * (‖D v‖ + ‖e‖) := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖sourceInverseOperator‖ * (‖D‖ * ‖v‖ + ‖e‖) := by
      gcongr
      exact D.le_opNorm _

/-- The physical-state radius used by the source can be supplied as an
explicit hypothesis, independently of any control or noise model. -/
theorem nominal_readout_physical_radius_bound
    (v e : ReadoutSpace)
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (physical_radius : ‖v‖ ≤ Real.sqrt 3) :
    ‖sourceInverseOperator ((sourceReadoutOperator + D) v + e) - v‖ ≤
      ‖sourceInverseOperator‖ * (‖e‖ + Real.sqrt 3 * ‖D‖) := by
  calc
    _ ≤ ‖sourceInverseOperator‖ * (‖D‖ * ‖v‖ + ‖e‖) :=
      nominal_readout_error_bound v e D
    _ ≤ ‖sourceInverseOperator‖ * (‖e‖ + Real.sqrt 3 * ‖D‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg sourceInverseOperator)
      have hmul := mul_le_mul_of_nonneg_left physical_radius (norm_nonneg D)
      nlinarith

/-- A control perturbation below the inverse condition scale preserves a
strict lower norm bound for every input vector. -/
theorem perturbed_readout_lower_bound
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (v : ReadoutSpace) :
    ‖v‖ ≤ ‖sourceInverseOperator‖ * ‖(sourceReadoutOperator + D) v‖ +
      ‖sourceInverseOperator‖ * ‖D‖ * ‖v‖ := by
  have h := congrArg (fun T : ReadoutSpace →L[ℝ] ReadoutSpace => T v)
    source_inverse_operator_left
  simp only [ContinuousLinearMap.mul_apply] at h
  have hv : v = sourceInverseOperator ((sourceReadoutOperator + D) v) -
      sourceInverseOperator (D v) := by
    simp only [ContinuousLinearMap.add_apply, map_add]
    rw [h]
    abel
  calc
    ‖v‖ = ‖sourceInverseOperator ((sourceReadoutOperator + D) v) -
        sourceInverseOperator (D v)‖ := congrArg norm hv
    _ ≤ ‖sourceInverseOperator ((sourceReadoutOperator + D) v)‖ +
        ‖sourceInverseOperator (D v)‖ := norm_sub_le _ _
    _ ≤ ‖sourceInverseOperator‖ * ‖(sourceReadoutOperator + D) v‖ +
        ‖sourceInverseOperator‖ * ‖D‖ * ‖v‖ := by
      have h₁ := sourceInverseOperator.le_opNorm ((sourceReadoutOperator + D) v)
      have h₂ := sourceInverseOperator.le_opNorm (D v)
      have h₃ := D.le_opNorm v
      nlinarith [norm_nonneg sourceInverseOperator]

/-- This is the useful small-control-error form of the preceding inequality. -/
theorem perturbed_readout_coercivity
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (v : ReadoutSpace) :
    (1 - ‖sourceInverseOperator‖ * ‖D‖) * ‖v‖ ≤
      ‖sourceInverseOperator‖ * ‖(sourceReadoutOperator + D) v‖ := by
  have h := perturbed_readout_lower_bound D v
  nlinarith

/-- Under the source's strict control threshold, the calibrated map is
one-to-one. The criterion is the inverse-operator formulation of
`‖D‖ < s_min(M)`. -/
theorem perturbed_readout_injective
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (small : ‖sourceInverseOperator‖ * ‖D‖ < 1) :
    Function.Injective (sourceReadoutOperator + D) := by
  intro x y hxy
  have hzero : (sourceReadoutOperator + D) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h := perturbed_readout_coercivity D (x - y)
  rw [hzero, norm_zero, mul_zero] at h
  have hnorm : ‖x - y‖ = 0 := by
    have hp : 0 < 1 - ‖sourceInverseOperator‖ * ‖D‖ := by linarith
    nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- In fifteen equal input/output dimensions, the same threshold makes
the calibrated map onto, hence every mean vector has a unique solution. -/
theorem perturbed_readout_bijective
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (small : ‖sourceInverseOperator‖ * ‖D‖ < 1) :
    Function.Bijective (sourceReadoutOperator + D) := by
  have hinj := perturbed_readout_injective D small
  exact ⟨hinj,
    LinearMap.surjective_of_injective
      (f := (sourceReadoutOperator + D).toLinearMap) hinj⟩

/-- When the perturbed map is calibrated, only observation noise remains.
The denominator is strictly positive under `small`. -/
theorem calibrated_readout_error_bound
    (D : ReadoutSpace →L[ℝ] ReadoutSpace)
    (small : ‖sourceInverseOperator‖ * ‖D‖ < 1)
    (v estimate e : ReadoutSpace)
    (measurement : (sourceReadoutOperator + D) estimate =
      (sourceReadoutOperator + D) v + e) :
    ‖estimate - v‖ ≤
      (‖sourceInverseOperator‖ * ‖e‖) /
        (1 - ‖sourceInverseOperator‖ * ‖D‖) := by
  have hp : 0 < 1 - ‖sourceInverseOperator‖ * ‖D‖ := by linarith
  have he : (sourceReadoutOperator + D) (estimate - v) = e := by
    rw [map_sub, measurement]
    abel
  have h := perturbed_readout_coercivity D (estimate - v)
  rw [he] at h
  exact (le_div_iff₀ hp).mpr (by simpa [mul_comm] using h)

end Continuance.SpinReadout
