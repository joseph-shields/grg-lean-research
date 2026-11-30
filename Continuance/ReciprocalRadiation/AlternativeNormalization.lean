import Continuance.ReciprocalRadiation.SupercriticalHyperbolicBinding
import Continuance.ReciprocalRadiation.ReciprocalObstruction

/-!
# PUB07: parameter-preserving alternative normalization

This proves the Section 5 coefficient and bridge-curvature identities within
the homogeneous ansatz. Local ODE continuation is a separate obligation.
-/

namespace Continuance.ReciprocalRadiation

/-- Positive source choice satisfying `c₁⁴=Λ/m`. -/
noncomputable def alternativeC1 (m Λ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Λ / m))

/-- Positive source choice satisfying `b²=m/Λ`. -/
noncomputable def alternativeBridgeScale (m Λ : ℝ) : ℝ :=
  Real.sqrt (m / Λ)

theorem alternative_c1_pos
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    0 < alternativeC1 m Λ := by
  unfold alternativeC1
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hΛ hm))

theorem alternative_bridge_scale_pos
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    0 < alternativeBridgeScale m Λ := by
  unfold alternativeBridgeScale
  exact Real.sqrt_pos.mpr (div_pos hm hΛ)

theorem alternative_c1_fourth
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    (alternativeC1 m Λ)^4 = Λ / m := by
  unfold alternativeC1
  have hinner : 0 ≤ Real.sqrt (Λ / m) := Real.sqrt_nonneg _
  have hroot := Real.sq_sqrt hinner
  have hratio := Real.sq_sqrt (le_of_lt (div_pos hΛ hm))
  calc
    (Real.sqrt (Real.sqrt (Λ / m)))^4 =
        ((Real.sqrt (Real.sqrt (Λ / m)))^2)^2 := by ring
    _ = (Real.sqrt (Λ / m))^2 := by rw [hroot]
    _ = Λ / m := hratio

theorem alternative_bridge_scale_sq
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    (alternativeBridgeScale m Λ)^2 = m / Λ := by
  unfold alternativeBridgeScale
  exact Real.sq_sqrt (le_of_lt (div_pos hm hΛ))

theorem alternative_c1_scale_relation
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    (alternativeC1 m Λ)^2 * alternativeBridgeScale m Λ = 1 := by
  have hc : 0 < alternativeC1 m Λ := alternative_c1_pos hm hΛ
  have hb : 0 < alternativeBridgeScale m Λ :=
    alternative_bridge_scale_pos hm hΛ
  have hc4 := alternative_c1_fourth hm hΛ
  have hb2 := alternative_bridge_scale_sq hm hΛ
  have hprod : (Λ / m) * (m / Λ) = 1 := by
    field_simp [ne_of_gt hm, ne_of_gt hΛ]
  have hzpos : 0 < (alternativeC1 m Λ)^2 *
      alternativeBridgeScale m Λ := mul_pos (sq_pos_of_pos hc) hb
  have hz2 : ((alternativeC1 m Λ)^2 *
      alternativeBridgeScale m Λ)^2 = 1 := by
    calc
      ((alternativeC1 m Λ)^2 * alternativeBridgeScale m Λ)^2 =
          (alternativeC1 m Λ)^4 * (alternativeBridgeScale m Λ)^2 := by ring
      _ = (Λ / m) * (m / Λ) := by rw [hc4, hb2]
      _ = 1 := hprod
  nlinarith

/-- Both physical radiation and cosmological-constant parameters are fixed
by the reciprocal coefficient map with the alternative bridge scale. -/
theorem alternative_parameters_preserved
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    (alternativeBridgeScale m Λ)^2 * Λ = m ∧
      reciprocalFutureLambda m (alternativeBridgeScale m Λ) = Λ := by
  have hb2 := alternative_bridge_scale_sq hm hΛ
  constructor
  · rw [hb2]
    field_simp [ne_of_gt hΛ]
  · unfold reciprocalFutureLambda
    rw [hb2]
    field_simp [ne_of_gt hm, ne_of_gt hΛ]

private theorem alternative_lambda_times_bridge
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    Λ * alternativeBridgeScale m Λ = Real.sqrt (m * Λ) := by
  have hb := alternative_bridge_scale_pos hm hΛ
  have hb2 := alternative_bridge_scale_sq hm hΛ
  have hsq : (Λ * alternativeBridgeScale m Λ)^2 = m * Λ := by
    rw [mul_pow, hb2]
    field_simp [ne_of_gt hΛ]
  nlinarith [Real.sq_sqrt (le_of_lt (mul_pos hm hΛ)),
    Real.sqrt_nonneg (m * Λ), mul_pos hΛ hb]

/-- Exact source bridge-curvature ratio for the alternative normalization. -/
theorem alternative_bridge_curvature_ratio
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    bridgeScalarCurvature k (alternativeBridgeScale m Λ) / (4 * Λ) =
      1 / Real.sqrt (subcriticalRatio m k Λ) := by
  have hb := alternative_bridge_scale_pos hm hΛ
  have hroot := Real.sqrt_pos.mpr (mul_pos hm hΛ)
  have hΛb := alternative_lambda_times_bridge hm hΛ
  rw [supercritical_sqrt_ratio_eq hm hk hΛ]
  unfold bridgeScalarCurvature
  field_simp [ne_of_gt hb, ne_of_gt hk, ne_of_gt hΛ, ne_of_gt hroot]
  rw [mul_comm Λ m]
  nlinarith [hΛb]

theorem alternative_bridge_curvature_strictly_below_physical
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : 9 * k^2 / 4 < m * Λ) :
    bridgeScalarCurvature k (alternativeBridgeScale m Λ) < 4 * Λ := by
  have hr := supercritical_ratio_gt_one hm hk hΛ hthreshold
  have hq : 1 < Real.sqrt (subcriticalRatio m k Λ) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hr
  have hratio := alternative_bridge_curvature_ratio hm hk hΛ
  have hden : 0 < 4 * Λ := by positivity
  have hqpos : 0 < Real.sqrt (subcriticalRatio m k Λ) := by linarith
  have hrec : 1 / Real.sqrt (subcriticalRatio m k Λ) < 1 := by
    exact (div_lt_one hqpos).mpr hq
  exact (div_lt_one hden).mp (hratio.trans_lt hrec)

theorem alternative_source_exact_example :
    subcriticalRatio 3 1 3 = 4 ∧
      alternativeBridgeScale 3 3 = 1 ∧
      bridgeScalarCurvature 1 (alternativeBridgeScale 3 3) = 6 ∧
      4 * (3 : ℝ) = 12 := by
  norm_num [subcriticalRatio, alternativeBridgeScale, bridgeScalarCurvature]

end Continuance.ReciprocalRadiation
