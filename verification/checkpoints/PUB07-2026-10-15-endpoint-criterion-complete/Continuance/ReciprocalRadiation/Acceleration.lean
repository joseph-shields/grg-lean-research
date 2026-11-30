import Continuance.ReciprocalRadiation.ConformalFuture

/-!
# PUB07: acceleration equation for the explicit radiation history

The first Friedmann equation and all endpoints are checked upstream. This
module differentiates the explicit positive branch once more and verifies
the source's second proper-time Friedmann equation.
-/

namespace Continuance.ReciprocalRadiation

/-- The squared radius satisfies the linear second-order equation
`x''=4H²(x−x_E)` at every proper time. -/
theorem supercritical_squared_radius_second_hasDerivAt
    (m k Λ t : ℝ) :
    HasDerivAt (deriv (supercriticalSquaredRadius m k Λ))
      (4 * (supercriticalH Λ)^2 *
        (supercriticalSquaredRadius m k Λ t -
          supercriticalE k Λ)) t := by
  let H := supercriticalH Λ
  let A := supercriticalA m k Λ
  let B := supercriticalB m k Λ
  let E := supercriticalE k Λ
  have hderivfun :
      (fun s => deriv (supercriticalSquaredRadius m k Λ) s) =
        (fun s => 2 * H *
          (A * Real.exp (2 * H * s) +
            B * Real.exp (-(2 * H * s)))) := by
    funext s
    exact (supercritical_squared_radius_hasDerivAt m k Λ s).deriv
  change HasDerivAt (fun s => deriv (supercriticalSquaredRadius m k Λ) s) _ t
  rw [hderivfun]
  have hlin : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) t := by
    convert (hasDerivAt_id t).const_mul (2 * H) using 1
    · funext s
      dsimp
    · ring
  have hplus := (Real.hasDerivAt_exp _).comp t hlin
  have hminus := (Real.hasDerivAt_exp _).comp t hlin.neg
  have htotal := ((hplus.const_mul A).add
    (hminus.const_mul B)).const_mul (2 * H)
  convert htotal using 1
  · funext s
    simp [H, A, B]
  · simp [supercriticalSquaredRadius, H, A, B]
    ring

/-- The positive physical radius has a second proper-time derivative. -/
theorem supercritical_radius_second_hasDerivAt
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (supercriticalRadius m k Λ))
      ((4 * (supercriticalH Λ)^2 *
          (supercriticalSquaredRadius m k Λ t - supercriticalE k Λ) *
          (2 * supercriticalRadius m k Λ t) -
        deriv (supercriticalSquaredRadius m k Λ) t *
          (2 * deriv (supercriticalRadius m k Λ) t)) /
        (2 * supercriticalRadius m k Λ t)^2) t := by
  have hnum := supercritical_squared_radius_second_hasDerivAt m k Λ t
  have hden :=
    (supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).const_mul 2
  have hdenne : 2 * supercriticalRadius m k Λ t ≠ 0 := by
    have ha := supercritical_radius_pos hm hk hΛ hthreshold ht
    positivity
  have hquot := hnum.div hden hdenne
  have hlocal :
      (deriv (supercriticalRadius m k Λ)) =ᶠ[nhds t]
        (fun s => deriv (supercriticalSquaredRadius m k Λ) s /
          (2 * supercriticalRadius m k Λ s)) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht] with s hs
    exact (supercritical_radius_hasDerivAt hm hk hΛ hthreshold hs).deriv
  simpa [(supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).deriv]
    using hquot.congr_of_eventuallyEq hlocal

private theorem acceleration_from_squared_radius_algebra
    (m k Λ H E a xp : ℝ) (ha : 0 < a) (hΛ : 0 < Λ)
    (hH : H^2 = Λ / 3) (hE : E = 3 * k / (2 * Λ))
    (henergy : xp^2 / 4 = m / 3 - k * a^2 + Λ / 3 * a^4) :
    ((4 * H^2 * (a^2 - E) * (2 * a) -
        xp * (2 * (xp / (2 * a)))) / (2 * a)^2) / a =
      Λ / 3 - m / (3 * a^4) := by
  rw [hH, hE]
  field_simp
  nlinarith [henergy]

/-- The explicit physical scale factor also satisfies the source's second
proper-time Friedmann equation at every positive time after the bang. -/
theorem supercritical_radius_acceleration
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (supercriticalRadius m k Λ)) t /
      supercriticalRadius m k Λ t =
        Λ / 3 - m / (3 * (supercriticalRadius m k Λ t)^4) := by
  have ha := supercritical_radius_pos hm hk hΛ hthreshold ht
  have hsq := supercritical_radius_sq hm hk hΛ hthreshold ht
  have hfirst := (supercritical_radius_hasDerivAt
    hm hk hΛ hthreshold ht).deriv
  have hsecond := (supercritical_radius_second_hasDerivAt
    hm hk hΛ hthreshold ht).deriv
  have henergy :
      (deriv (supercriticalSquaredRadius m k Λ) t)^2 / 4 =
        m / 3 - k * (supercriticalRadius m k Λ t)^2 +
          Λ / 3 * (supercriticalRadius m k Λ t)^4 := by
    rw [supercritical_squared_radius_energy m k Λ t (le_of_lt hm) hΛ,
      ← hsq]
    ring
  rw [hsecond, hfirst]
  rw [← hsq]
  exact acceleration_from_squared_radius_algebra m k Λ
    (supercriticalH Λ) (supercriticalE k Λ)
    (supercriticalRadius m k Λ t)
    (deriv (supercriticalSquaredRadius m k Λ) t)
    ha hΛ (supercritical_H_sq Λ (le_of_lt hΛ)) rfl henergy

/-- The full source radiation model: both proper-time Friedmann equations,
a finite bang, strict expansion to infinite radius over infinite proper
time, and finite remaining conformal duration. -/
structure FullRadiationHistory (m k Λ : ℝ) where
  endpoints : FirstFriedmannFullHistory m k Λ
  acceleration : ∀ t, endpoints.expanding.bangTime < t →
    deriv (deriv endpoints.expanding.radius) t /
      endpoints.expanding.radius t =
        Λ / 3 - m / (3 * (endpoints.expanding.radius t)^4)

noncomputable def supercriticalFullRadiationHistory
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    FullRadiationHistory m k Λ where
  endpoints := supercriticalFirstFriedmannFullHistory
    hm hk hΛ hthreshold
  acceleration := by
    intro t ht
    exact supercritical_radius_acceleration hm hk hΛ hthreshold ht

/-- PUB07 Proposition 4.1: a full expanding homogeneous radiation history
exists exactly above the printed threshold. -/
theorem pub07_proposition_4_1
    (m k Λ : ℝ) (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    Nonempty (FullRadiationHistory m k Λ) ↔
      m * Λ > 9 / 4 * k^2 := by
  constructor
  · rintro ⟨h⟩
    exact expanding_history_requires_strict_threshold
      hm (le_of_lt hk) hΛ h.endpoints.expanding
  · intro hthreshold
    exact ⟨supercriticalFullRadiationHistory hm hk hΛ hthreshold⟩

end Continuance.ReciprocalRadiation
