import Continuance.ReciprocalRadiation.SupercriticalBranch

/-!
# PUB07: finite remaining conformal duration

The explicit supercritical scale factor grows at least exponentially after a
finite proper time. Its reciprocal is then bounded by an integrable decaying
exponential. Local continuity supplies the finite intervening interval.
-/

namespace Continuance.ReciprocalRadiation
open MeasureTheory

/-- A quantitative reciprocal-scale bound on the tail of the actual
supercritical radiation solution. -/
theorem supercritical_reciprocal_tail_bound
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t →
      1 / supercriticalRadius m k Λ t ≤
        (1 / Real.sqrt (supercriticalA m k Λ / 2)) *
          Real.exp (-(supercriticalH Λ * t)) := by
  obtain ⟨T, hTpos, htail⟩ :=
    supercritical_squared_radius_exponential_lower_tail
      hm hk hΛ hthreshold
  refine ⟨T, hTpos, ?_⟩
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le hTpos ht
  have hA := supercritical_A_pos hm hk hΛ hthreshold
  let c := Real.sqrt (supercriticalA m k Λ / 2)
  have hc : 0 < c := by
    dsimp [c]
    exact Real.sqrt_pos.2 (by positivity)
  have ha := supercritical_radius_pos hm hk hΛ hthreshold htpos
  have hsq := supercritical_radius_sq hm hk hΛ hthreshold htpos
  have hc_sq : c^2 = supercriticalA m k Λ / 2 := by
    dsimp [c]
    exact Real.sq_sqrt (by positivity)
  have hexpsq : (Real.exp (supercriticalH Λ * t))^2 =
      Real.exp (2 * supercriticalH Λ * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbound := htail t ht
  have hlower : c * Real.exp (supercriticalH Λ * t) ≤
      supercriticalRadius m k Λ t := by
    have hleft : 0 ≤ c * Real.exp (supercriticalH Λ * t) := by positivity
    have hleftsq :
        (c * Real.exp (supercriticalH Λ * t))^2 ≤
          (supercriticalRadius m k Λ t)^2 := by
      rw [hsq, mul_pow, hc_sq, hexpsq]
      exact hbound
    nlinarith
  calc
    1 / supercriticalRadius m k Λ t ≤
        1 / (c * Real.exp (supercriticalH Λ * t)) :=
      one_div_le_one_div_of_le (by positivity) hlower
    _ = (1 / Real.sqrt (supercriticalA m k Λ / 2)) *
          Real.exp (-(supercriticalH Λ * t)) := by
      dsimp [c]
      rw [Real.exp_neg]
      field_simp

/-- The future conformal-time integrand has a finite tail after some finite
positive proper time. -/
theorem supercritical_reciprocal_integrable_tail
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    ∃ T : ℝ, 0 < T ∧
      IntegrableOn (fun t : ℝ => 1 / supercriticalRadius m k Λ t)
        (Set.Ioi T) := by
  obtain ⟨T, hTpos, hbound⟩ :=
    supercritical_reciprocal_tail_bound hm hk hΛ hthreshold
  refine ⟨T, hTpos, ?_⟩
  have hH := supercritical_H_pos hΛ
  have hbase : IntegrableOn
      (fun t : ℝ => Real.exp (-(supercriticalH Λ) * t))
      (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (by linarith : -(supercriticalH Λ) < 0) T
  have hmajorant : IntegrableOn
      (fun t : ℝ =>
        (1 / Real.sqrt (supercriticalA m k Λ / 2)) *
          Real.exp (-(supercriticalH Λ * t))) (Set.Ioi T) := by
    simpa only [IntegrableOn, neg_mul] using hbase.const_mul
      (1 / Real.sqrt (supercriticalA m k Λ / 2))
  apply Integrable.mono' hmajorant
  · have hmeas : Measurable
        (fun t : ℝ => 1 / supercriticalRadius m k Λ t) := by
      exact measurable_const.div
        (supercritical_radius_continuous m k Λ).measurable
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hTpos ht
    have ha := supercritical_radius_pos hm hk hΛ hthreshold htpos
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (div_pos one_pos ha))]
    exact hbound t (le_of_lt ht)

/-- From every positive proper time, the remaining conformal-time integral
`∫ dt/a(t)` is finite. -/
theorem supercritical_finite_remaining_conformal_duration
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (fun t : ℝ => 1 / supercriticalRadius m k Λ t)
      (Set.Ioi t₀) := by
  obtain ⟨T, hTpos, htail⟩ :=
    supercritical_reciprocal_integrable_tail hm hk hΛ hthreshold
  by_cases horder : T ≤ t₀
  · exact htail.mono_set (Set.Ioi_subset_Ioi horder)
  · have hcont : ContinuousOn
        (fun t : ℝ => 1 / supercriticalRadius m k Λ t)
        (Set.Icc t₀ T) := by
      exact continuousOn_const.div
        (supercritical_radius_continuous m k Λ).continuousOn
        (fun t ht => ne_of_gt
          (supercritical_radius_pos hm hk hΛ hthreshold
            (lt_of_lt_of_le ht₀ ht.1)))
    have hcompact : IntegrableOn
        (fun t : ℝ => 1 / supercriticalRadius m k Λ t)
        (Set.Icc t₀ T) := hcont.integrableOn_Icc
    apply (hcompact.union htail).mono_set
    intro t ht
    by_cases hle : t ≤ T
    · exact Or.inl ⟨le_of_lt ht, hle⟩
    · exact Or.inr (lt_of_not_ge hle)

/-- The source endpoint conditions, with its first proper-time Friedmann
equation as the dynamical law. The second acceleration equation is audited
separately before claiming the whole source model. -/
structure FirstFriedmannFullHistory (m k Λ : ℝ) where
  expanding : ExpandingRadiationHistory m k Λ
  finite_remaining_conformal : ∀ t,
    expanding.bangTime < t →
      IntegrableOn (fun u : ℝ => 1 / expanding.radius u) (Set.Ioi t)

noncomputable def supercriticalFirstFriedmannFullHistory
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    FirstFriedmannFullHistory m k Λ where
  expanding := supercriticalExpandingHistory hm hk hΛ hthreshold
  finite_remaining_conformal := by
    intro t ht
    exact supercritical_finite_remaining_conformal_duration
      hm hk hΛ hthreshold ht

/-- Complete endpoint equivalence for the first Friedmann equation. -/
theorem pub07_first_friedmann_endpoint_criterion
    (m k Λ : ℝ) (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    Nonempty (FirstFriedmannFullHistory m k Λ) ↔
      m * Λ > 9 / 4 * k^2 := by
  constructor
  · rintro ⟨h⟩
    exact expanding_history_requires_strict_threshold
      hm (le_of_lt hk) hΛ h.expanding
  · intro hthreshold
    exact ⟨supercriticalFirstFriedmannFullHistory hm hk hΛ hthreshold⟩

end Continuance.ReciprocalRadiation
