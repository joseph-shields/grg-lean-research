import Continuance.ReciprocalRadiation.SignedLocalContinuation

/-!
# PUB07: conformal pullback of the explicit old expanding branch

This bridges the already checked proper-time radiation solution to the
Section 5 inverse-scale ODE wherever a conformal-time parametrization is
given. It does not yet construct the endpoint conformal chart.
-/

namespace Continuance.ReciprocalRadiation

/-- The exact inverse scale of the explicit supercritical old branch. -/
noncomputable def supercriticalInverseScale (m k Λ t : ℝ) : ℝ :=
  1 / supercriticalRadius m k Λ t

theorem supercritical_inverse_scale_tendsto_zero
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    Filter.Tendsto (supercriticalInverseScale m k Λ)
      Filter.atTop (nhds 0) := by
  convert (tendsto_inv_atTop_zero.comp
    (supercritical_radius_tendsto_atTop hm hk hΛ hthreshold)) using 1
  funext t
  simp [supercriticalInverseScale, one_div]

theorem inverse_polynomial_eq_radius_energy
    {m k Λ a : ℝ} (ha : a ≠ 0) :
    inverseRadiationPolynomial m k Λ (1 / a) =
      radiationPotential m k Λ a / a^4 := by
  unfold inverseRadiationPolynomial radiationPotential
  field_simp [ha]
  ring

/-- The actual supercritical proper-time branch has the positive square-root
speed required by the old inverse-scale conformal ODE. -/
theorem supercritical_inverse_speed
    {m k Λ t : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) (ht : 0 < t) :
    Real.sqrt (inverseRadiationPolynomial m k Λ
      (supercriticalInverseScale m k Λ t)) =
      deriv (supercriticalRadius m k Λ) t /
        supercriticalRadius m k Λ t := by
  let a := supercriticalRadius m k Λ t
  let v := deriv (supercriticalRadius m k Λ) t
  have ha : 0 < a := supercritical_radius_pos hm hk hΛ hthreshold ht
  have hv : 0 < v := supercritical_radius_deriv_pos hm hk hΛ hthreshold ht
  have henergy : a^2 * v^2 = radiationPotential m k Λ a :=
    supercritical_radius_friedmann hm hk hΛ hthreshold ht
  have hsq : (v / a)^2 =
      inverseRadiationPolynomial m k Λ (1 / a) := by
    rw [inverse_polynomial_eq_radius_energy (ne_of_gt ha), ← henergy]
    field_simp [ne_of_gt ha]
  unfold supercriticalInverseScale
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hv ha)]

/-- Any conformal-time parametrization of the explicit old proper-time
branch obeys the precise signed inverse-scale ODE while proper time is
positive. Its endpoint chart and limit are separate obligations. -/
theorem supercritical_inverse_conformal_pullback
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ → ℝ} {η : ℝ} (ht : 0 < t η)
    (htderiv : HasDerivAt t
      (supercriticalRadius m k Λ (t η)) η) :
    HasDerivAt (fun ξ => supercriticalInverseScale m k Λ (t ξ))
      (signedInverseField m k Λ
        (supercriticalInverseScale m k Λ (t η))) η := by
  let a := supercriticalRadius m k Λ (t η)
  let v := deriv (supercriticalRadius m k Λ) (t η)
  have ha : 0 < a := supercritical_radius_pos hm hk hΛ hthreshold ht
  have hrad : HasDerivAt (fun ξ => supercriticalRadius m k Λ (t ξ))
      (v * a) η := by
    convert (supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).comp η
      htderiv using 1
    · funext ξ
      rfl
    · dsimp [v, a]
      rw [(supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).deriv]
  have hinv := hrad.inv (ne_of_gt ha)
  have hspeed := supercritical_inverse_speed hm hk hΛ hthreshold ht
  convert hinv using 1
  · funext ξ
    simp [supercriticalInverseScale, one_div]
  · unfold signedInverseField
    rw [hspeed]
    dsimp [a, v]
    field_simp [ne_of_gt ha]

end Continuance.ReciprocalRadiation
