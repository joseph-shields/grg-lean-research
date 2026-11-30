import Continuance.ReciprocalRadiation.EndpointNecessity

/-!
# PUB07: explicit above-threshold radiation branch

The source's hyperbolic bang-starting solution is written equivalently as
an exponential pair. The exact parameter factorization keeps the strict
threshold visible in the positive growing-mode coefficient.
-/

namespace Continuance.ReciprocalRadiation

noncomputable def supercriticalH (Λ : ℝ) : ℝ := Real.sqrt (Λ / 3)
noncomputable def supercriticalE (k Λ : ℝ) : ℝ := criticalRadiusSq k Λ
noncomputable def supercriticalA (m k Λ : ℝ) : ℝ :=
  (Real.sqrt (m * Λ) - 3 * k / 2) / (2 * Λ)
noncomputable def supercriticalB (m k Λ : ℝ) : ℝ :=
  (Real.sqrt (m * Λ) + 3 * k / 2) / (2 * Λ)

/-- Squared scale factor on the expanding branch, with bang proper time zero. -/
noncomputable def supercriticalSquaredRadius (m k Λ t : ℝ) : ℝ :=
  supercriticalE k Λ +
    supercriticalA m k Λ * Real.exp (2 * supercriticalH Λ * t) -
    supercriticalB m k Λ * Real.exp (-(2 * supercriticalH Λ * t))

theorem supercritical_H_pos {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < supercriticalH Λ := by
  unfold supercriticalH
  exact Real.sqrt_pos.2 (by positivity)

theorem supercritical_E_pos {k Λ : ℝ}
    (hk : 0 < k) (hΛ : 0 < Λ) :
    0 < supercriticalE k Λ := by
  unfold supercriticalE criticalRadiusSq
  positivity

theorem supercritical_A_pos {m k Λ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    0 < supercriticalA m k Λ := by
  have hprod : 0 ≤ m * Λ := le_of_lt (mul_pos hm hΛ)
  have hsqrt := Real.sq_sqrt hprod
  have hsqrt_nonneg := Real.sqrt_nonneg (m * Λ)
  have hnum : 0 < Real.sqrt (m * Λ) - 3 * k / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (m * Λ) - 3 * k / 2)]
  unfold supercriticalA
  exact div_pos hnum (by positivity)

theorem supercritical_B_pos {m k Λ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ) :
    0 < supercriticalB m k Λ := by
  unfold supercriticalB
  apply div_pos
  · have hprod : 0 < m * Λ := mul_pos hm hΛ
    have hroot : 0 < Real.sqrt (m * Λ) := Real.sqrt_pos.2 hprod
    positivity
  · positivity

theorem supercritical_E_eq_B_sub_A
    (m k Λ : ℝ) (hΛ : Λ ≠ 0) :
    supercriticalE k Λ =
      supercriticalB m k Λ - supercriticalA m k Λ := by
  unfold supercriticalE criticalRadiusSq supercriticalA supercriticalB
  field_simp
  ring

theorem supercritical_H_sq (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (supercriticalH Λ)^2 = Λ / 3 := by
  unfold supercriticalH
  exact Real.sq_sqrt (by positivity)

theorem supercritical_AB_identity
    (m k Λ : ℝ) (hm : 0 ≤ m) (hΛ : 0 < Λ) :
    4 * (supercriticalH Λ)^2 *
      supercriticalA m k Λ * supercriticalB m k Λ =
        m / 3 - 3 * k^2 / (4 * Λ) := by
  have hroot : (Real.sqrt (m * Λ))^2 = m * Λ :=
    Real.sq_sqrt (mul_nonneg hm (le_of_lt hΛ))
  have hroot' : (Real.sqrt (Λ * m))^2 = Λ * m := by
    rw [mul_comm Λ m]
    exact hroot
  rw [supercritical_H_sq Λ (le_of_lt hΛ)]
  unfold supercriticalA supercriticalB
  field_simp
  nlinarith [hroot']

theorem supercritical_squared_radius_at_bang
    (m k Λ : ℝ) (hΛ : Λ ≠ 0) :
    supercriticalSquaredRadius m k Λ 0 = 0 := by
  unfold supercriticalSquaredRadius
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [supercritical_E_eq_B_sub_A m k Λ hΛ]
  ring

/-- The explicit squared-radius branch has a positive derivative whenever
the source threshold makes its growing-mode coefficient positive. -/
theorem supercritical_squared_radius_hasDerivAt
    (m k Λ t : ℝ) :
    HasDerivAt (supercriticalSquaredRadius m k Λ)
      (2 * supercriticalH Λ *
        (supercriticalA m k Λ * Real.exp (2 * supercriticalH Λ * t) +
          supercriticalB m k Λ *
            Real.exp (-(2 * supercriticalH Λ * t)))) t := by
  let H := supercriticalH Λ
  let A := supercriticalA m k Λ
  let B := supercriticalB m k Λ
  let E := supercriticalE k Λ
  have hlin : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) t := by
    convert (hasDerivAt_id t).const_mul (2 * H) using 1
    · funext s
      dsimp
    · ring
  have hpositive := (Real.hasDerivAt_exp _).comp t hlin
  have hnegative := (Real.hasDerivAt_exp _).comp t hlin.neg
  have htotal := ((hpositive.const_mul A).const_add E).sub
    (hnegative.const_mul B)
  convert htotal using 1
  · funext s
    simp [supercriticalSquaredRadius, H, A, B, E]
  · simp [H, A, B]
    ring

theorem supercritical_squared_radius_deriv_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) (t : ℝ) :
    0 < deriv (supercriticalSquaredRadius m k Λ) t := by
  rw [(supercritical_squared_radius_hasDerivAt m k Λ t).deriv]
  have hH := supercritical_H_pos hΛ
  have hA := supercritical_A_pos hm hk hΛ hthreshold
  have hB := supercritical_B_pos hm hk hΛ
  positivity

theorem supercritical_squared_radius_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    0 < supercriticalSquaredRadius m k Λ t := by
  have hmono : StrictMono (supercriticalSquaredRadius m k Λ) :=
    strictMono_of_deriv_pos
      (supercritical_squared_radius_deriv_pos hm hk hΛ hthreshold)
  simpa [supercritical_squared_radius_at_bang m k Λ (ne_of_gt hΛ)]
    using hmono ht

private theorem exponential_pair_energy
    (m k Λ H E A B e f : ℝ) (hΛ : Λ ≠ 0)
    (hEF : e * f = 1)
    (hH : H^2 = Λ / 3)
    (hE : E = 3 * k / (2 * Λ))
    (hAB : 4 * H^2 * A * B = m / 3 - 3 * k^2 / (4 * Λ)) :
    (2 * H * (A * e + B * f))^2 / 4 =
      m / 3 - k * (E + A * e - B * f) +
        Λ / 3 * (E + A * e - B * f)^2 := by
  calc
    (2 * H * (A * e + B * f))^2 / 4 =
        H^2 * (A * e + B * f)^2 := by ring
    _ = H^2 * (A * e - B * f)^2 +
          4 * H^2 * A * B * (e * f) := by ring
    _ = H^2 * (A * e - B * f)^2 + 4 * H^2 * A * B := by
      rw [hEF]
      ring
    _ = m / 3 - k * (E + A * e - B * f) +
          Λ / 3 * (E + A * e - B * f)^2 := by
      rw [hH] at hAB ⊢
      rw [hE]
      rw [hAB]
      field_simp
      ring

/-- The explicit squared radius solves the source first Friedmann equation
in proper time, before taking its positive square root. -/
theorem supercritical_squared_radius_energy
    (m k Λ t : ℝ) (hm : 0 ≤ m) (hΛ : 0 < Λ) :
    (deriv (supercriticalSquaredRadius m k Λ) t)^2 / 4 =
      m / 3 - k * supercriticalSquaredRadius m k Λ t +
        Λ / 3 * (supercriticalSquaredRadius m k Λ t)^2 := by
  let H := supercriticalH Λ
  let E := supercriticalE k Λ
  let A := supercriticalA m k Λ
  let B := supercriticalB m k Λ
  let e := Real.exp (2 * H * t)
  let f := Real.exp (-(2 * H * t))
  have hEF : e * f = 1 := by
    dsimp [e, f]
    rw [← Real.exp_add]
    simp
  have hH : H^2 = Λ / 3 := supercritical_H_sq Λ (le_of_lt hΛ)
  have hE : E = 3 * k / (2 * Λ) := rfl
  have hAB : 4 * H^2 * A * B =
      m / 3 - 3 * k^2 / (4 * Λ) :=
    supercritical_AB_identity m k Λ hm hΛ
  have halg := exponential_pair_energy m k Λ H E A B e f
    (ne_of_gt hΛ) hEF hH hE hAB
  rw [(supercritical_squared_radius_hasDerivAt m k Λ t).deriv]
  simpa only [H, E, A, B, e, f, supercriticalSquaredRadius]
    using halg

/-- Physical scale factor of the above-threshold branch. -/
noncomputable def supercriticalRadius (m k Λ t : ℝ) : ℝ :=
  Real.sqrt (supercriticalSquaredRadius m k Λ t)

theorem supercritical_radius_at_bang
    (m k Λ : ℝ) (hΛ : Λ ≠ 0) :
    supercriticalRadius m k Λ 0 = 0 := by
  rw [supercriticalRadius,
    supercritical_squared_radius_at_bang m k Λ hΛ]
  simp

theorem supercritical_radius_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    0 < supercriticalRadius m k Λ t := by
  unfold supercriticalRadius
  exact Real.sqrt_pos.2
    (supercritical_squared_radius_pos hm hk hΛ hthreshold ht)

theorem supercritical_radius_sq
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    (supercriticalRadius m k Λ t)^2 =
      supercriticalSquaredRadius m k Λ t := by
  unfold supercriticalRadius
  exact Real.sq_sqrt
    (le_of_lt (supercritical_squared_radius_pos hm hk hΛ hthreshold ht))

theorem supercritical_radius_hasDerivAt
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (supercriticalRadius m k Λ)
      (deriv (supercriticalSquaredRadius m k Λ) t /
        (2 * supercriticalRadius m k Λ t)) t := by
  have hxpos := supercritical_squared_radius_pos hm hk hΛ hthreshold ht
  have hsqrt := (supercritical_squared_radius_hasDerivAt m k Λ t).sqrt
    (ne_of_gt hxpos)
  change HasDerivAt (supercriticalRadius m k Λ) _ t at hsqrt
  simpa only [supercriticalRadius,
    (supercritical_squared_radius_hasDerivAt m k Λ t).deriv]
    using hsqrt

theorem supercritical_radius_deriv_pos
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    0 < deriv (supercriticalRadius m k Λ) t := by
  rw [(supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).deriv]
  exact div_pos (supercritical_squared_radius_deriv_pos hm hk hΛ hthreshold t)
    (by have ha := supercritical_radius_pos hm hk hΛ hthreshold ht
        positivity)

/-- The physical scale factor satisfies the exact proper-time Friedmann
equation at every positive time after the finite bang. -/
theorem supercritical_radius_friedmann
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2)
    {t : ℝ} (ht : 0 < t) :
    (supercriticalRadius m k Λ t)^2 *
      (deriv (supercriticalRadius m k Λ) t)^2 =
        radiationPotential m k Λ (supercriticalRadius m k Λ t) := by
  have ha := supercritical_radius_pos hm hk hΛ hthreshold ht
  have hsq := supercritical_radius_sq hm hk hΛ hthreshold ht
  have hderiv := (supercritical_radius_hasDerivAt hm hk hΛ hthreshold ht).deriv
  calc
    (supercriticalRadius m k Λ t)^2 *
        (deriv (supercriticalRadius m k Λ) t)^2 =
        (deriv (supercriticalSquaredRadius m k Λ) t)^2 / 4 := by
      rw [hderiv]
      field_simp
      ring
    _ = m / 3 - k * supercriticalSquaredRadius m k Λ t +
          Λ / 3 * (supercriticalSquaredRadius m k Λ t)^2 :=
      supercritical_squared_radius_energy m k Λ t (le_of_lt hm) hΛ
    _ = radiationPotential m k Λ (supercriticalRadius m k Λ t) := by
      rw [← hsq]
      unfold radiationPotential
      ring

theorem supercritical_radius_continuous (m k Λ : ℝ) :
    Continuous (supercriticalRadius m k Λ) := by
  unfold supercriticalRadius supercriticalSquaredRadius
  fun_prop

/-- The positive growing exponential sends the physical scale factor to
infinity at infinite proper time. -/
theorem supercritical_radius_tendsto_atTop
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    Filter.Tendsto (supercriticalRadius m k Λ)
      Filter.atTop Filter.atTop := by
  have hH := supercritical_H_pos hΛ
  have hA := supercritical_A_pos hm hk hΛ hthreshold
  have hlin : Filter.Tendsto
      (fun t : ℝ => 2 * supercriticalH Λ * t)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by positivity)
  have hexp : Filter.Tendsto
      (fun t : ℝ => Real.exp (2 * supercriticalH Λ * t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hexpneg : Filter.Tendsto
      (fun t : ℝ => Real.exp (-(2 * supercriticalH Λ * t)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp hlin)
  have hbig : Filter.Tendsto
      (fun t : ℝ => supercriticalA m k Λ *
        Real.exp (2 * supercriticalH Λ * t))
      Filter.atTop Filter.atTop := hexp.const_mul_atTop hA
  have hsmall : Filter.Tendsto
      (fun t : ℝ => supercriticalE k Λ -
        supercriticalB m k Λ *
          Real.exp (-(2 * supercriticalH Λ * t)))
      Filter.atTop (nhds (supercriticalE k Λ)) := by
    simpa using (tendsto_const_nhds.sub (hexpneg.const_mul _))
  have hsum := hbig.atTop_add hsmall
  have hx : Filter.Tendsto (supercriticalSquaredRadius m k Λ)
      Filter.atTop Filter.atTop := by
    convert hsum using 1
    funext t
    simp [supercriticalSquaredRadius]
    ring
  exact Real.tendsto_sqrt_atTop.comp hx

/-- The strict-threshold explicit branch realizes every property of the
proper-time expanding-history contract used for the necessary direction.
Finite remaining conformal duration is a further endpoint obligation. -/
noncomputable def supercriticalExpandingHistory
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    ExpandingRadiationHistory m k Λ where
  bangTime := 0
  radius := supercriticalRadius m k Λ
  continuous_from_bang :=
    (supercritical_radius_continuous m k Λ).continuousOn
  radius_at_bang :=
    supercritical_radius_at_bang m k Λ (ne_of_gt hΛ)
  positive_after_bang := fun _ ht =>
    supercritical_radius_pos hm hk hΛ hthreshold ht
  increasing_after_bang := fun _ ht =>
    supercritical_radius_deriv_pos hm hk hΛ hthreshold ht
  friedmann_proper_time := fun _ ht =>
    supercritical_radius_friedmann hm hk hΛ hthreshold ht
  unbounded_future :=
    supercritical_radius_tendsto_atTop hm hk hΛ hthreshold

/-- Beyond a finite proper time, the squared scale factor dominates a
positive growing exponential. This quantitative bound drives the future
conformal-time integrability proof. -/
theorem supercritical_squared_radius_exponential_lower_tail
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hthreshold : m * Λ > 9 / 4 * k^2) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t →
      supercriticalA m k Λ / 2 *
          Real.exp (2 * supercriticalH Λ * t) ≤
        supercriticalSquaredRadius m k Λ t := by
  have hH := supercritical_H_pos hΛ
  have hA := supercritical_A_pos hm hk hΛ hthreshold
  have hB := supercritical_B_pos hm hk hΛ
  have hlin : Filter.Tendsto
      (fun t : ℝ => 2 * supercriticalH Λ * t)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by positivity)
  have hexp : Filter.Tendsto
      (fun t : ℝ => Real.exp (2 * supercriticalH Λ * t))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1
    (hexp.eventually_ge_atTop 2)
  refine ⟨max T₀ 1, lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (le_max_right _ _), ?_⟩
  intro t ht
  have ht₀ : 0 ≤ t := by
    have h := le_trans (le_max_right T₀ 1) ht
    linarith
  have he : 2 ≤ Real.exp (2 * supercriticalH Λ * t) :=
    hT₀ t (le_trans (le_max_left _ _) ht)
  have hf : Real.exp (-(2 * supercriticalH Λ * t)) ≤ 1 := by
    have harg : -(2 * supercriticalH Λ * t) ≤ 0 := by
      nlinarith [mul_nonneg (le_of_lt hH) ht₀]
    simpa using (Real.exp_le_exp.mpr harg)
  have hE := supercritical_E_eq_B_sub_A m k Λ (ne_of_gt hΛ)
  unfold supercriticalSquaredRadius
  rw [hE]
  nlinarith [mul_nonneg (le_of_lt hB) (sub_nonneg.mpr hf),
    mul_nonneg (le_of_lt hA) (sub_nonneg.mpr (by linarith :
      0 ≤ Real.exp (2 * supercriticalH Λ * t) - 2))]

end Continuance.ReciprocalRadiation
