import Continuance.ReciprocalRadiation.SubcriticalBranches

/-!
# PUB07: binding the source hyperbolic family above threshold

The source's Eq. (20) uses `r` and `u=2H(t-tB)`. The checked expanding history
uses an exponential pair with bang time zero. This module identifies them at
arbitrary bang time by an exact positive-parameter change of variables.
-/

namespace Continuance.ReciprocalRadiation

theorem supercritical_ratio_gt_one
    {m k Λ : ℝ} (_hm : 0 < m) (hk : 0 < k) (_hΛ : 0 < Λ)
    (hthreshold : 9 * k^2 / 4 < m * Λ) :
    1 < subcriticalRatio m k Λ := by
  have hden : 0 < 9 * k^2 := by positivity
  have hnum : 9 * k^2 < 4 * m * Λ := by linarith
  unfold subcriticalRatio
  exact (one_lt_div hden).mpr hnum

theorem supercritical_sqrt_ratio_eq
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    Real.sqrt (subcriticalRatio m k Λ) =
      2 * Real.sqrt (m * Λ) / (3 * k) := by
  have hprod : 0 < m * Λ := mul_pos hm hΛ
  have hratio : 0 ≤ subcriticalRatio m k Λ := by
    unfold subcriticalRatio
    positivity
  have hqnonneg : 0 ≤ 2 * Real.sqrt (m * Λ) / (3 * k) := by
    positivity
  have hroot : (Real.sqrt (m * Λ))^2 = m * Λ :=
    Real.sq_sqrt hprod.le
  have hq2 : (2 * Real.sqrt (m * Λ) / (3 * k))^2 =
      subcriticalRatio m k Λ := by
    unfold subcriticalRatio
    field_simp [ne_of_gt hk]
    nlinarith [hroot]
  have hsqrt2 := Real.sq_sqrt hratio
  nlinarith [Real.sqrt_nonneg (subcriticalRatio m k Λ)]

theorem supercritical_hyperbolic_growing_coefficient
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    criticalRadiusSq k Λ *
        (Real.sqrt (subcriticalRatio m k Λ) - 1) / 2 =
      supercriticalA m k Λ := by
  rw [supercritical_sqrt_ratio_eq hm hk hΛ]
  unfold criticalRadiusSq supercriticalA
  field_simp [ne_of_gt hk, ne_of_gt hΛ]

theorem supercritical_hyperbolic_decaying_coefficient
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    criticalRadiusSq k Λ *
        (Real.sqrt (subcriticalRatio m k Λ) + 1) / 2 =
      supercriticalB m k Λ := by
  rw [supercritical_sqrt_ratio_eq hm hk hΛ]
  unfold criticalRadiusSq supercriticalB
  field_simp [ne_of_gt hk, ne_of_gt hΛ]

private theorem hyperbolic_to_exponential (E q u : ℝ) :
    E * (1 - Real.cosh u + q * Real.sinh u) =
      E + E * (q - 1) / 2 * Real.exp u -
        E * (q + 1) / 2 * Real.exp (-u) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- The source hyperbolic branch equals the already checked expanding
exponential branch, with arbitrary bang time made explicit. -/
theorem supercritical_source_hyperbolic_eq_exponential
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (tB t : ℝ) :
    subcriticalSquaredRadius m k Λ tB t =
      supercriticalSquaredRadius m k Λ (t - tB) := by
  let E := criticalRadiusSq k Λ
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let u := subcriticalPhase Λ tB t
  have hA : E * (q - 1) / 2 = supercriticalA m k Λ :=
    supercritical_hyperbolic_growing_coefficient hm hk hΛ
  have hB : E * (q + 1) / 2 = supercriticalB m k Λ :=
    supercritical_hyperbolic_decaying_coefficient hm hk hΛ
  change E * (1 - Real.cosh u + q * Real.sinh u) =
    E + supercriticalA m k Λ *
      Real.exp (2 * supercriticalH Λ * (t - tB)) -
      supercriticalB m k Λ *
        Real.exp (-(2 * supercriticalH Λ * (t - tB)))
  rw [hyperbolic_to_exponential, hA, hB]
  rfl

end Continuance.ReciprocalRadiation
