import Continuance.ReciprocalRadiation.OldConformalImageInverse
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# PUB07: one-sided derivative of the explicit old inverse radius

The old positive inverse radius is extended by zero at its finite conformal
endpoint. We prove its derivative from the old side by convergence of the
interior signed ODE derivative. Equality with a separate local solution is
not asserted in this module.
-/

namespace Continuance.ReciprocalRadiation

noncomputable def oldEndpointInverseScale
    (m k Λ t₀ η : ℝ) : ℝ := by
  classical
  exact if η < supercriticalConformalEndpoint m k Λ t₀ then
    supercriticalInverseScale m k Λ
      (supercriticalConformalImageInverse m k Λ t₀ η)
    else 0

theorem old_endpoint_inverse_scale_at_endpoint (m k Λ t₀ : ℝ) :
    oldEndpointInverseScale m k Λ t₀
      (supercriticalConformalEndpoint m k Λ t₀) = 0 := by
  simp [oldEndpointInverseScale]

theorem old_endpoint_inverse_scale_of_lt
    {m k Λ t₀ η : ℝ}
    (hη : η < supercriticalConformalEndpoint m k Λ t₀) :
    oldEndpointInverseScale m k Λ t₀ η =
      supercriticalInverseScale m k Λ
        (supercriticalConformalImageInverse m k Λ t₀ η) := by
  simp [oldEndpointInverseScale, hη]

theorem supercritical_conformal_endpoint_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    0 < supercriticalConformalEndpoint m k Λ t₀ := by
  have htu : t₀ < t₀ + 1 := by linarith
  have hpos := supercritical_conformal_time_pos_after_origin
    hm hk hΛ hthreshold ht₀ htu
  have hlt := supercritical_conformal_time_lt_endpoint
    hm hk hΛ hthreshold ht₀ (lt_trans ht₀ htu)
  linarith

theorem old_endpoint_inverse_scale_interior_deriv
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ η : ℝ} (ht₀ : 0 < t₀)
    (hη : η ∈ Set.Ioo 0 (supercriticalConformalEndpoint m k Λ t₀)) :
    HasDerivAt (oldEndpointInverseScale m k Λ t₀)
      (signedInverseField m k Λ (oldEndpointInverseScale m k Λ t₀ η)) η := by
  let E := supercriticalConformalEndpoint m k Λ t₀
  let g := supercriticalConformalImageInverse m k Λ t₀
  let S : ℝ → ℝ := fun x => supercriticalInverseScale m k Λ (g x)
  have hmem : η ∈ supercriticalConformalImage m k Λ t₀ := by
    apply supercritical_conformal_tail_interval_mem_image hm hk hΛ hthreshold ht₀
    simpa [supercritical_conformal_time_at_origin] using hη
  obtain ⟨hgpos, hcoord⟩ := supercritical_conformal_image_inverse_spec hmem
  have hode : HasDerivAt S (signedInverseField m k Λ (S η)) η := by
    have hraw := supercritical_conformal_image_inverse_ode
      hm hk hΛ hthreshold ht₀ hgpos
    rw [hcoord] at hraw
    exact hraw
  have heq : oldEndpointInverseScale m k Λ t₀ =ᶠ[nhds η] S := by
    filter_upwards [eventually_lt_nhds hη.2] with ξ hξ
    exact old_endpoint_inverse_scale_of_lt hξ
  have hderiv := hode.congr_of_eventuallyEq heq
  simpa [old_endpoint_inverse_scale_of_lt hη.2] using hderiv

/-- The explicit old inverse radius reaches zero with the source's negative
square-root derivative when approached from physical old conformal time. -/
theorem old_endpoint_inverse_scale_left_derivative
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivWithinAt (oldEndpointInverseScale m k Λ t₀)
      (-supercriticalH Λ)
      (Set.Iic (supercriticalConformalEndpoint m k Λ t₀))
      (supercriticalConformalEndpoint m k Λ t₀) := by
  let E := supercriticalConformalEndpoint m k Λ t₀
  let f := oldEndpointInverseScale m k Λ t₀
  let S : ℝ → ℝ := fun η => supercriticalInverseScale m k Λ
    (supercriticalConformalImageInverse m k Λ t₀ η)
  have hE : 0 < E := supercritical_conformal_endpoint_pos
    hm hk hΛ hthreshold ht₀
  have hSlimit : Filter.Tendsto S (nhdsWithin E (Set.Iio E)) (nhds 0) :=
    supercritical_inverse_scale_tendsto_conformal_endpoint
      hm hk hΛ hthreshold ht₀
  have hEq : f =ᶠ[nhdsWithin E (Set.Iio E)] S := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact old_endpoint_inverse_scale_of_lt hη
  have hflimit : Filter.Tendsto f
      (nhdsWithin E (Set.Ioo 0 E)) (nhds 0) := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hE]
    exact Filter.Tendsto.congr' hEq.symm hSlimit
  have hcont : ContinuousWithinAt f (Set.Ioo 0 E) E := by
    simpa [ContinuousWithinAt, f, E, old_endpoint_inverse_scale_at_endpoint]
      using hflimit
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 E) := by
    intro η hη
    exact (old_endpoint_inverse_scale_interior_deriv hm hk hΛ hthreshold
      ht₀ hη).differentiableAt.differentiableWithinAt
  have hfieldlim : Filter.Tendsto
      (fun η => signedInverseField m k Λ (S η))
      (nhdsWithin E (Set.Iio E))
      (nhds (-supercriticalH Λ)) := by
    have hcontfield :=
      (signed_inverse_field_smooth_at_zero (m := m) (k := k) hΛ).continuousAt
    have hraw := hcontfield.tendsto.comp hSlimit
    rw [signed_inverse_field_zero (m := m) (k := k) (le_of_lt hΛ)] at hraw
    simpa only [Function.comp_def] using hraw
  have hderivEq : (fun η => deriv f η) =ᶠ[nhdsWithin E (Set.Iio E)]
      (fun η => signedInverseField m k Λ (S η)) := by
    filter_upwards [Ioo_mem_nhdsLT hE] with η hη
    have hderiv := (old_endpoint_inverse_scale_interior_deriv
      hm hk hΛ hthreshold ht₀ hη).deriv
    simpa [f, S, old_endpoint_inverse_scale_of_lt hη.2] using hderiv
  have hderivlim : Filter.Tendsto (fun η => deriv f η)
      (nhdsWithin E (Set.Iio E)) (nhds (-supercriticalH Λ)) :=
    Filter.Tendsto.congr' hderivEq.symm hfieldlim
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    hdiff hcont (Ioo_mem_nhdsLT hE) hderivlim

end Continuance.ReciprocalRadiation
