import Continuance.ReciprocalRadiation.OldConformalCoordinate

/-!
# PUB07: one inverse on the old conformal-coordinate image

The global inverse is defined only by its positive-proper-time image contract.
Off that image its value is irrelevant. At every image point it agrees locally
with the inverse-function-theorem chart, so it has the physical derivative.
-/

namespace Continuance.ReciprocalRadiation

def supercriticalConformalImage
    (m k Λ t₀ : ℝ) : Set ℝ :=
  {η | ∃ t : ℝ, 0 < t ∧ supercriticalConformalTime m k Λ t₀ t = η}

noncomputable def supercriticalConformalImageInverse
    (m k Λ t₀ η : ℝ) : ℝ := by
  classical
  exact if h : η ∈ supercriticalConformalImage m k Λ t₀ then
    Classical.choose h else 0

theorem supercritical_conformal_image_inverse_spec
    {m k Λ t₀ η : ℝ}
    (hη : η ∈ supercriticalConformalImage m k Λ t₀) :
    0 < supercriticalConformalImageInverse m k Λ t₀ η ∧
      supercriticalConformalTime m k Λ t₀
        (supercriticalConformalImageInverse m k Λ t₀ η) = η := by
  unfold supercriticalConformalImageInverse
  classical
  rw [dite_eq_left hη]
  exact Classical.choose_spec hη

theorem supercritical_conformal_image_inverse_left
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    supercriticalConformalImageInverse m k Λ t₀
      (supercriticalConformalTime m k Λ t₀ t) = t := by
  have hmem : supercriticalConformalTime m k Λ t₀ t ∈
      supercriticalConformalImage m k Λ t₀ := ⟨t, ht, rfl⟩
  obtain ⟨hgpos, hgf⟩ := supercritical_conformal_image_inverse_spec hmem
  exact (supercritical_conformal_time_strictMonoOn
    hm hk hΛ hthreshold ht₀).injOn hgpos ht hgf

/-- The coordinate image is open because each finite point has an inverse
chart on a neighborhood of its conformal-time value. -/
theorem supercritical_conformal_image_open
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IsOpen (supercriticalConformalImage m k Λ t₀) := by
  rw [isOpen_iff_mem_nhds]
  intro η hη
  obtain ⟨t, ht, rfl⟩ := hη
  obtain ⟨l, hl0, _hlleft, hlright, hlderiv, _hlode⟩ :=
    supercritical_conformal_local_inverse hm hk hΛ hthreshold ht₀ ht
  have hlpos : ∀ᶠ ξ in nhds (supercriticalConformalTime m k Λ t₀ t),
      0 < l ξ :=
    hlderiv.continuousAt.eventually (by simpa [hl0] using eventually_gt_nhds ht)
  exact (hlpos.and hlright).mono (fun ξ hξ => ⟨l ξ, hξ.1, hξ.2⟩)

/-- Every finite proper-time coordinate lies strictly below the future
conformal endpoint. -/
theorem supercritical_conformal_time_lt_endpoint
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    supercriticalConformalTime m k Λ t₀ t <
      supercriticalConformalEndpoint m k Λ t₀ := by
  let f := supercriticalConformalTime m k Λ t₀
  let E := supercriticalConformalEndpoint m k Λ t₀
  have hlim : Filter.Tendsto f Filter.atTop (nhds E) :=
    supercritical_conformal_time_tendsto_endpoint hm hk hΛ hthreshold ht₀
  have hmono := supercritical_conformal_time_strictMonoOn
    hm hk hΛ hthreshold ht₀
  have hle (u : ℝ) (hu : 0 < u) : f u ≤ E := by
    apply ge_of_tendsto hlim
    exact (Filter.eventually_gt_atTop u).mono (fun v huv =>
      (hmono hu (lt_trans hu huv) huv).le)
  have htu : t < t + 1 := by linarith
  exact lt_of_lt_of_le
    (hmono ht (lt_trans ht htu) htu) (hle (t + 1) (lt_trans ht htu))

/-- Every conformal value strictly between the chosen origin and the future
endpoint belongs to the positive-time coordinate image. -/
theorem supercritical_conformal_tail_interval_mem_image
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ η : ℝ} (ht₀ : 0 < t₀)
    (hη : η ∈ Set.Ioo
      (supercriticalConformalTime m k Λ t₀ t₀)
      (supercriticalConformalEndpoint m k Λ t₀)) :
    η ∈ supercriticalConformalImage m k Λ t₀ := by
  let f := supercriticalConformalTime m k Λ t₀
  let E := supercriticalConformalEndpoint m k Λ t₀
  have hlim : Filter.Tendsto f Filter.atTop (nhds E) :=
    supercritical_conformal_time_tendsto_endpoint hm hk hΛ hthreshold ht₀
  have hlarge : ∀ᶠ u in Filter.atTop, η < f u :=
    hlim.eventually (eventually_gt_nhds hη.2)
  obtain ⟨u, htu, hfu⟩ := ((Filter.eventually_gt_atTop t₀).and hlarge).exists
  have hcont : ContinuousOn f (Set.Icc t₀ u) := by
    intro v hv
    exact (supercritical_conformal_time_hasDerivAt hm hk hΛ hthreshold
      ht₀ (lt_of_lt_of_le ht₀ hv.1)).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hvEq⟩ :=
    (intermediate_value_Icc htu.le hcont) ⟨hη.1.le, hfu.le⟩
  exact ⟨v, lt_of_lt_of_le ht₀ hv.1, hvEq⟩

/-- Approaching the finite conformal endpoint from below forces the unique
old proper-time inverse to diverge to positive infinity. -/
theorem supercritical_conformal_image_inverse_tendsto_atTop
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Filter.Tendsto (supercriticalConformalImageInverse m k Λ t₀)
      (nhdsWithin (supercriticalConformalEndpoint m k Λ t₀)
        (Set.Iio (supercriticalConformalEndpoint m k Λ t₀)))
      Filter.atTop := by
  let f := supercriticalConformalTime m k Λ t₀
  let E := supercriticalConformalEndpoint m k Λ t₀
  let g := supercriticalConformalImageInverse m k Λ t₀
  have hmono := supercritical_conformal_time_strictMonoOn
    hm hk hΛ hthreshold ht₀
  apply Filter.tendsto_atTop.2
  intro M
  let u := max M t₀ + 1
  have htu : t₀ < u := by dsimp [u]; linarith [le_max_right M t₀]
  have hMu : M < u := by dsimp [u]; linarith [le_max_left M t₀]
  have hu : 0 < u := lt_trans ht₀ htu
  have hfuE : f u < E :=
    supercritical_conformal_time_lt_endpoint hm hk hΛ hthreshold ht₀ hu
  have hfu0 : f t₀ < f u :=
    hmono ht₀ hu htu
  have habove : ∀ᶠ η in nhdsWithin E (Set.Iio E), f u < η :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hfuE)
  have hbelow : ∀ᶠ η in nhdsWithin E (Set.Iio E), η < E :=
    self_mem_nhdsWithin
  filter_upwards [habove, hbelow] with η hgt hlt
  have hmem : η ∈ supercriticalConformalImage m k Λ t₀ :=
    supercritical_conformal_tail_interval_mem_image hm hk hΛ hthreshold
      ht₀ ⟨lt_trans hfu0 hgt, hlt⟩
  obtain ⟨hgpos, hfg⟩ := supercritical_conformal_image_inverse_spec hmem
  have hug : u < g η := by
    by_contra hnot
    have hgu : g η ≤ u := le_of_not_gt hnot
    have hfle : f (g η) ≤ f u := by
      rcases lt_or_eq_of_le hgu with hstrict | heq
      · exact (hmono hgpos hu hstrict).le
      · simp [heq]
    linarith
  exact le_of_lt (lt_trans hMu hug)

theorem supercritical_inverse_scale_tendsto_conformal_endpoint
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Filter.Tendsto
      (fun η => supercriticalInverseScale m k Λ
        (supercriticalConformalImageInverse m k Λ t₀ η))
      (nhdsWithin (supercriticalConformalEndpoint m k Λ t₀)
        (Set.Iio (supercriticalConformalEndpoint m k Λ t₀)))
      (nhds 0) := by
  exact (supercritical_inverse_scale_tendsto_zero hm hk hΛ hthreshold).comp
    (supercritical_conformal_image_inverse_tendsto_atTop
      hm hk hΛ hthreshold ht₀)

/-- The image inverse agrees locally with the analytic local inverse, and
therefore has the correct physical derivative at every image point. -/
theorem supercritical_conformal_image_inverse_hasDerivAt
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt (supercriticalConformalImageInverse m k Λ t₀)
      (supercriticalRadius m k Λ t)
      (supercriticalConformalTime m k Λ t₀ t) := by
  let f := supercriticalConformalTime m k Λ t₀
  let g := supercriticalConformalImageInverse m k Λ t₀
  obtain ⟨l, hl0, _hlleft, hlright, hlderiv, _hlode⟩ :=
    supercritical_conformal_local_inverse hm hk hΛ hthreshold ht₀ ht
  have hlpos : ∀ᶠ η in nhds (f t), 0 < l η :=
    hlderiv.continuousAt.eventually (by simpa [hl0] using eventually_gt_nhds ht)
  have heq : g =ᶠ[nhds (f t)] l := by
    filter_upwards [hlpos, hlright] with η hpos hrightη
    have hmem : η ∈ supercriticalConformalImage m k Λ t₀ :=
      ⟨l η, hpos, hrightη⟩
    obtain ⟨hgpos, hgf⟩ := supercritical_conformal_image_inverse_spec hmem
    exact (supercritical_conformal_time_strictMonoOn
      hm hk hΛ hthreshold ht₀).injOn hgpos hpos (hgf.trans hrightη.symm)
  exact hlderiv.congr_of_eventuallyEq heq

theorem supercritical_conformal_image_inverse_ode
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt
      (fun η => supercriticalInverseScale m k Λ
        (supercriticalConformalImageInverse m k Λ t₀ η))
      (signedInverseField m k Λ (supercriticalInverseScale m k Λ t))
      (supercriticalConformalTime m k Λ t₀ t) := by
  have hleft := supercritical_conformal_image_inverse_left
    hm hk hΛ hthreshold ht₀ ht
  have hderiv := supercritical_conformal_image_inverse_hasDerivAt
    hm hk hΛ hthreshold ht₀ ht
  have hpull := supercritical_inverse_conformal_pullback
    (t := supercriticalConformalImageInverse m k Λ t₀)
    (η := supercriticalConformalTime m k Λ t₀ t)
    hm hk hΛ hthreshold (by simpa [hleft] using ht)
    (by simpa [hleft] using hderiv)
  simpa [hleft] using hpull

end Continuance.ReciprocalRadiation
