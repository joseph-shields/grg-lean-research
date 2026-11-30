import Continuance.ReciprocalRadiation.GlobalConformalPullback
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# PUB07: conformal coordinate of the explicit expanding old branch

The coordinate is the finite-interval proper-time integral of 1/a.
The global finite future endpoint and its inverse remain separate.
-/

namespace Continuance.ReciprocalRadiation

noncomputable def supercriticalConformalTime
    (m k Λ t₀ t : ℝ) : ℝ :=
  ∫ u in t₀..t, 1 / supercriticalRadius m k Λ u

/-- Finite future conformal endpoint measured from positive proper time `t₀`. -/
noncomputable def supercriticalConformalEndpoint
    (m k Λ t₀ : ℝ) : ℝ :=
  ∫ u in Set.Ioi t₀, 1 / supercriticalRadius m k Λ u

theorem supercritical_conformal_time_tendsto_endpoint
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Filter.Tendsto (supercriticalConformalTime m k Λ t₀)
      Filter.atTop (nhds (supercriticalConformalEndpoint m k Λ t₀)) := by
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀
    (supercritical_finite_remaining_conformal_duration
      hm hk hΛ hthreshold ht₀) Filter.tendsto_id

theorem supercritical_conformal_time_hasDerivAt
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt (supercriticalConformalTime m k Λ t₀)
      (1 / supercriticalRadius m k Λ t) t := by
  let f : ℝ → ℝ := fun u => 1 / supercriticalRadius m k Λ u
  have hf : ∀ u ∈ Set.Ioi (0 : ℝ), ContinuousAt f u := by
    intro u hu
    exact continuousAt_const.div
      (supercritical_radius_continuous m k Λ).continuousAt
      (ne_of_gt (supercritical_radius_pos hm hk hΛ hthreshold hu))
  have hcont : ContinuousOn f (Set.uIcc t₀ t) := by
    intro u hu
    have hu' : 0 < u := by
      by_cases hle : t₀ ≤ t
      · rw [Set.uIcc_of_le hle] at hu
        exact lt_of_lt_of_le ht₀ hu.1
      · rw [Set.uIcc_of_ge (le_of_not_ge hle)] at hu
        exact lt_of_lt_of_le ht hu.1
    exact (hf u hu').continuousWithinAt
  have hint : IntervalIntegrable f MeasureTheory.volume t₀ t :=
    hcont.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (nhds t)
      MeasureTheory.volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hf t ht
  change HasDerivAt (fun x => ∫ u in t₀..x, f u) (f t) t
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hf t ht)

theorem supercritical_conformal_time_deriv_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    0 < deriv (supercriticalConformalTime m k Λ t₀) t := by
  rw [(supercritical_conformal_time_hasDerivAt hm hk hΛ hthreshold ht₀ ht).deriv]
  exact one_div_pos.mpr (supercritical_radius_pos hm hk hΛ hthreshold ht)

theorem supercritical_conformal_time_strictMonoOn
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    StrictMonoOn (supercriticalConformalTime m k Λ t₀)
      (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro t ht
    exact (supercritical_conformal_time_hasDerivAt
      hm hk hΛ hthreshold ht₀ ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact supercritical_conformal_time_deriv_pos
      hm hk hΛ hthreshold ht₀ ht

theorem supercritical_conformal_time_at_origin
    (m k Λ t₀ : ℝ) :
    supercriticalConformalTime m k Λ t₀ t₀ = 0 := by
  simp [supercriticalConformalTime]

theorem supercritical_conformal_time_pos_after_origin
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (htt₀ : t₀ < t) :
    0 < supercriticalConformalTime m k Λ t₀ t := by
  have ht : 0 < t := lt_trans ht₀ htt₀
  have hmono := supercritical_conformal_time_strictMonoOn
    hm hk hΛ hthreshold ht₀
  simpa [supercritical_conformal_time_at_origin] using
    hmono ht₀ ht htt₀

/-- Every positive proper-time point has a genuine local inverse conformal
chart. The derivative gives the old physical orientation `dt/dη = a₋`.
The theorem does not include the limiting endpoint at infinite proper time. -/
theorem supercritical_conformal_local_inverse
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    ∃ g : ℝ → ℝ,
      g (supercriticalConformalTime m k Λ t₀ t) = t ∧
      (∀ᶠ u in nhds t,
        g (supercriticalConformalTime m k Λ t₀ u) = u) ∧
      (∀ᶠ η in nhds (supercriticalConformalTime m k Λ t₀ t),
        supercriticalConformalTime m k Λ t₀ (g η) = η) ∧
      HasDerivAt g (supercriticalRadius m k Λ t)
        (supercriticalConformalTime m k Λ t₀ t) ∧
      HasDerivAt (fun η => supercriticalInverseScale m k Λ (g η))
        (signedInverseField m k Λ (supercriticalInverseScale m k Λ t))
        (supercriticalConformalTime m k Λ t₀ t) := by
  let f := supercriticalConformalTime m k Λ t₀
  let a := supercriticalRadius m k Λ t
  have ha : 0 < a := supercritical_radius_pos hm hk hΛ hthreshold ht
  have hevent : ∀ᶠ u in nhds t,
      HasDerivAt f (1 / supercriticalRadius m k Λ u) u :=
    (eventually_gt_nhds ht).mono (fun u hu =>
      supercritical_conformal_time_hasDerivAt
        hm hk hΛ hthreshold ht₀ hu)
  have hcont : ContinuousAt (fun u => 1 / supercriticalRadius m k Λ u) t :=
    continuousAt_const.div
      (supercritical_radius_continuous m k Λ).continuousAt (ne_of_gt ha)
  have hstrict : HasStrictDerivAt f (1 / a) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hevent hcont
  have hnonzero : 1 / a ≠ 0 := ne_of_gt (one_div_pos.mpr ha)
  let g := HasStrictDerivAt.localInverse f (1 / a) t hstrict hnonzero
  have hleft := hstrict.eventually_left_inverse hnonzero
  have hright := hstrict.eventually_right_inverse hnonzero
  have hg0 : g (f t) = t := hleft.self_of_nhds
  have hgderiv : HasDerivAt g a (f t) := by
    convert (hstrict.to_localInverse hnonzero).hasDerivAt using 1
    simp [a, one_div]
  refine ⟨g, hg0, hleft, hright, hgderiv, ?_⟩
  have hpull := supercritical_inverse_conformal_pullback
    (t := g) (η := f t) hm hk hΛ hthreshold
    (by simpa [hg0] using ht)
    (by simpa [hg0, a] using hgderiv)
  simpa [f, hg0] using hpull

end Continuance.ReciprocalRadiation
