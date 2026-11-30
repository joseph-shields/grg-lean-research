import Continuance.ReciprocalRadiation.Acceleration

/-!
# PUB07: the two explicit critical squared-radius branches

These lemmas bind the source's displayed lower and upper formulas to both
physical Friedmann equations at positive radius and the missing-endpoint
classification. The signed reciprocal matching proof is in
`CriticalReciprocalBridge.lean`.
-/

namespace Continuance.ReciprocalRadiation
open MeasureTheory

/-- Source Eq. (17), with bang time chosen as zero. -/
noncomputable def criticalLowerSquaredRadius (k Λ t : ℝ) : ℝ :=
  criticalRadiusSq k Λ * (1 - Real.exp (-(2 * supercriticalH Λ * t)))

/-- Source Eq. (17) with its arbitrary bang time. -/
noncomputable def criticalLowerSquaredRadiusAt (k Λ tB t : ℝ) : ℝ :=
  criticalLowerSquaredRadius k Λ (t - tB)

/-- Source Eq. (18), with positive integration constant `C`. -/
noncomputable def criticalUpperSquaredRadius (k Λ C t : ℝ) : ℝ :=
  criticalRadiusSq k Λ + C * Real.exp (2 * supercriticalH Λ * t)

theorem critical_lower_squared_radius_at_bang (k Λ : ℝ) :
    criticalLowerSquaredRadius k Λ 0 = 0 := by
  simp [criticalLowerSquaredRadius]

theorem critical_lower_squared_radius_at_bang_time (k Λ tB : ℝ) :
    criticalLowerSquaredRadiusAt k Λ tB tB = 0 := by
  simpa [criticalLowerSquaredRadiusAt] using
    critical_lower_squared_radius_at_bang k Λ

/-- The lower critical branch starts above zero and stays strictly below the
finite Einstein-static squared radius at every positive proper time. -/
theorem critical_lower_squared_radius_between
    {k Λ t : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (ht : 0 < t) :
    0 < criticalLowerSquaredRadius k Λ t ∧
      criticalLowerSquaredRadius k Λ t < criticalRadiusSq k Λ := by
  have hE : 0 < criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  have hH := supercritical_H_pos hΛ
  have hexp : Real.exp (-(2 * supercriticalH Λ * t)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hH ht]
  have hexppos : 0 < Real.exp (-(2 * supercriticalH Λ * t)) := Real.exp_pos _
  unfold criticalLowerSquaredRadius
  constructor
  · exact mul_pos hE (sub_pos.mpr hexp)
  · nlinarith [mul_pos hE hexppos]

theorem critical_lower_at_squared_radius_between
    {k Λ tB t : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (ht : tB < t) :
    0 < criticalLowerSquaredRadiusAt k Λ tB t ∧
      criticalLowerSquaredRadiusAt k Λ tB t < criticalRadiusSq k Λ := by
  exact critical_lower_squared_radius_between hk hΛ (sub_pos.mpr ht)

/-- The upper critical family remains above a positive squared radius for
every finite proper time, so it has no zero-radius bang. -/
theorem critical_upper_squared_radius_above_critical
    {k Λ C : ℝ} (_hk : 0 < k) (_hΛ : 0 < Λ) (hC : 0 < C)
    (t : ℝ) :
    criticalRadiusSq k Λ < criticalUpperSquaredRadius k Λ C t := by
  unfold criticalUpperSquaredRadius
  have he : 0 < C * Real.exp (2 * supercriticalH Λ * t) :=
    mul_pos hC (Real.exp_pos _)
  linarith

theorem critical_upper_squared_radius_pos
    {k Λ C : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (hC : 0 < C)
    (t : ℝ) : 0 < criticalUpperSquaredRadius k Λ C t := by
  have hE : 0 < criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  exact lt_trans hE (critical_upper_squared_radius_above_critical hk hΛ hC t)

/-- At the fixed parameter product the proper-time squared-radius energy
polynomial is an exact square. -/
theorem critical_squared_radius_polynomial
    {m k Λ : ℝ} (hΛ : 0 < Λ) (hfixed : m * Λ = 9 / 4 * k^2)
    (x : ℝ) :
    m / 3 - k * x + Λ / 3 * x^2 =
      Λ / 3 * (x - criticalRadiusSq k Λ)^2 := by
  unfold criticalRadiusSq
  field_simp
  nlinarith [hfixed]

theorem critical_lower_hasDerivAt (k Λ t : ℝ) :
    HasDerivAt (criticalLowerSquaredRadius k Λ)
      (2 * supercriticalH Λ * criticalRadiusSq k Λ *
        Real.exp (-(2 * supercriticalH Λ * t))) t := by
  let H := supercriticalH Λ
  let E := criticalRadiusSq k Λ
  have hlin : HasDerivAt (fun s : ℝ => -(2 * H * s)) (-(2 * H)) t := by
    convert (hasDerivAt_id t).const_mul (-(2 * H)) using 1
    · funext s
      dsimp
      ring
    · ring
  have hexp := (Real.hasDerivAt_exp _).comp t hlin
  have htotal := (hexp.const_mul (-E)).const_add E
  convert htotal using 1
  · funext s
    simp [criticalLowerSquaredRadius, H, E]
    ring
  · simp [H]
    ring

theorem critical_upper_hasDerivAt (k Λ C t : ℝ) :
    HasDerivAt (criticalUpperSquaredRadius k Λ C)
      (2 * supercriticalH Λ * C *
        Real.exp (2 * supercriticalH Λ * t)) t := by
  let H := supercriticalH Λ
  let E := criticalRadiusSq k Λ
  have hlin : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) t := by
    convert (hasDerivAt_id t).const_mul (2 * H) using 1
    · funext s
      dsimp
    · ring
  have hexp := (Real.hasDerivAt_exp _).comp t hlin
  have htotal := (hexp.const_mul C).const_add E
  convert htotal using 1
  · funext s
    simp [criticalUpperSquaredRadius, H, E]
  · simp [H]
    ring

theorem critical_lower_squared_radius_energy
    {m k Λ : ℝ} (hΛ : 0 < Λ) (hfixed : m * Λ = 9 / 4 * k^2)
    (t : ℝ) :
    (deriv (criticalLowerSquaredRadius k Λ) t)^2 / 4 =
      m / 3 - k * criticalLowerSquaredRadius k Λ t +
        Λ / 3 * (criticalLowerSquaredRadius k Λ t)^2 := by
  rw [(critical_lower_hasDerivAt k Λ t).deriv,
    critical_squared_radius_polynomial hΛ hfixed]
  rw [← supercritical_H_sq Λ (le_of_lt hΛ)]
  unfold criticalLowerSquaredRadius
  ring

theorem critical_upper_squared_radius_energy
    {m k Λ : ℝ} (hΛ : 0 < Λ) (hfixed : m * Λ = 9 / 4 * k^2)
    (C t : ℝ) :
    (deriv (criticalUpperSquaredRadius k Λ C) t)^2 / 4 =
      m / 3 - k * criticalUpperSquaredRadius k Λ C t +
        Λ / 3 * (criticalUpperSquaredRadius k Λ C t)^2 := by
  rw [(critical_upper_hasDerivAt k Λ C t).deriv,
    critical_squared_radius_polynomial hΛ hfixed]
  rw [← supercritical_H_sq Λ (le_of_lt hΛ)]
  unfold criticalUpperSquaredRadius
  ring

/-- Translating the bang time preserves the exact first Friedmann equation. -/
theorem critical_lower_at_squared_radius_energy
    {m k Λ : ℝ} (hΛ : 0 < Λ) (hfixed : m * Λ = 9 / 4 * k^2)
    (tB t : ℝ) :
    (deriv (criticalLowerSquaredRadiusAt k Λ tB) t)^2 / 4 =
      m / 3 - k * criticalLowerSquaredRadiusAt k Λ tB t +
        Λ / 3 * (criticalLowerSquaredRadiusAt k Λ tB t)^2 := by
  have hshift : HasDerivAt (fun s : ℝ => s - tB) 1 t := by
    simpa using (hasDerivAt_id t).sub_const tB
  have hcomp := (critical_lower_hasDerivAt k Λ (t - tB)).comp t hshift
  have hderiv : deriv (criticalLowerSquaredRadiusAt k Λ tB) t =
      deriv (criticalLowerSquaredRadius k Λ) (t - tB) := by
    change deriv (criticalLowerSquaredRadius k Λ ∘ fun s : ℝ => s - tB) t = _
    rw [hcomp.deriv, (critical_lower_hasDerivAt k Λ (t - tB)).deriv]
    simp
  rw [hderiv]
  exact critical_lower_squared_radius_energy hΛ hfixed (t - tB)

theorem critical_lower_squared_radius_second_hasDerivAt (k Λ t : ℝ) :
    HasDerivAt (deriv (criticalLowerSquaredRadius k Λ))
      (4 * (supercriticalH Λ)^2 *
        (criticalLowerSquaredRadius k Λ t - criticalRadiusSq k Λ)) t := by
  let H := supercriticalH Λ
  let E := criticalRadiusSq k Λ
  have hderivfun :
      (fun s => deriv (criticalLowerSquaredRadius k Λ) s) =
        (fun s => 2 * H * E * Real.exp (-(2 * H * s))) := by
    funext s
    exact (critical_lower_hasDerivAt k Λ s).deriv
  change HasDerivAt (fun s => deriv (criticalLowerSquaredRadius k Λ) s) _ t
  rw [hderivfun]
  have hlin : HasDerivAt (fun s : ℝ => -(2 * H * s)) (-(2 * H)) t := by
    convert (hasDerivAt_id t).const_mul (-(2 * H)) using 1
    · funext s
      dsimp
      ring
    · ring
  have hexp := (Real.hasDerivAt_exp _).comp t hlin
  have htotal := hexp.const_mul (2 * H * E)
  convert htotal using 1
  · funext s
    simp [H, E]
  · simp [criticalLowerSquaredRadius, H, E]
    ring

theorem critical_upper_squared_radius_second_hasDerivAt (k Λ C t : ℝ) :
    HasDerivAt (deriv (criticalUpperSquaredRadius k Λ C))
      (4 * (supercriticalH Λ)^2 *
        (criticalUpperSquaredRadius k Λ C t - criticalRadiusSq k Λ)) t := by
  let H := supercriticalH Λ
  let E := criticalRadiusSq k Λ
  have hderivfun :
      (fun s => deriv (criticalUpperSquaredRadius k Λ C) s) =
        (fun s => 2 * H * C * Real.exp (2 * H * s)) := by
    funext s
    exact (critical_upper_hasDerivAt k Λ C s).deriv
  change HasDerivAt (fun s => deriv (criticalUpperSquaredRadius k Λ C) s) _ t
  rw [hderivfun]
  have hlin : HasDerivAt (fun s : ℝ => 2 * H * s) (2 * H) t := by
    convert (hasDerivAt_id t).const_mul (2 * H) using 1
    · funext s
      dsimp
    · ring
  have hexp := (Real.hasDerivAt_exp _).comp t hlin
  have htotal := hexp.const_mul (2 * H * C)
  convert htotal using 1
  · funext s
    simp [H]
  · simp [criticalUpperSquaredRadius, H]
    ring

theorem critical_lower_at_deriv (k Λ tB t : ℝ) :
    deriv (criticalLowerSquaredRadiusAt k Λ tB) t =
      deriv (criticalLowerSquaredRadius k Λ) (t - tB) := by
  have hshift : HasDerivAt (fun s : ℝ => s - tB) 1 t := by
    simpa using (hasDerivAt_id t).sub_const tB
  have hcomp := (critical_lower_hasDerivAt k Λ (t - tB)).comp t hshift
  change deriv (criticalLowerSquaredRadius k Λ ∘ fun s : ℝ => s - tB) t = _
  rw [hcomp.deriv, (critical_lower_hasDerivAt k Λ (t - tB)).deriv]
  simp

theorem critical_lower_at_squared_radius_second_hasDerivAt (k Λ tB t : ℝ) :
    HasDerivAt (deriv (criticalLowerSquaredRadiusAt k Λ tB))
      (4 * (supercriticalH Λ)^2 *
        (criticalLowerSquaredRadiusAt k Λ tB t - criticalRadiusSq k Λ)) t := by
  have hfun :
      (fun s => deriv (criticalLowerSquaredRadiusAt k Λ tB) s) =
        (fun s => deriv (criticalLowerSquaredRadius k Λ) (s - tB)) := by
    funext s
    exact critical_lower_at_deriv k Λ tB s
  change HasDerivAt (fun s => deriv (criticalLowerSquaredRadiusAt k Λ tB) s) _ t
  rw [hfun]
  have hshift : HasDerivAt (fun s : ℝ => s - tB) 1 t := by
    simpa using (hasDerivAt_id t).sub_const tB
  have hcomp :=
    (critical_lower_squared_radius_second_hasDerivAt k Λ (t - tB)).comp t hshift
  convert hcomp using 1
  · funext s
    rfl
  · simp [criticalLowerSquaredRadiusAt]

private theorem sqrt_radius_hasDerivAt
    (x : ℝ → ℝ) {t : ℝ} (hx : 0 < x t)
    (hxd : HasDerivAt x (deriv x t) t) :
    HasDerivAt (fun s => Real.sqrt (x s))
      (deriv x t / (2 * Real.sqrt (x t))) t := by
  exact hxd.sqrt (ne_of_gt hx)

private theorem sqrt_radius_second_hasDerivAt
    (x : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) {t xpp : ℝ}
    (ht : t ∈ U) (hpos : ∀ s ∈ U, 0 < x s)
    (hxd : ∀ s ∈ U, HasDerivAt x (deriv x s) s)
    (hxpp : HasDerivAt (deriv x) xpp t) :
    HasDerivAt (deriv (fun s => Real.sqrt (x s)))
      ((xpp * (2 * Real.sqrt (x t)) -
        deriv x t * (2 * deriv (fun s => Real.sqrt (x s)) t)) /
          (2 * Real.sqrt (x t))^2) t := by
  have hfirst := sqrt_radius_hasDerivAt x (hpos t ht) (hxd t ht)
  have hden := hfirst.const_mul 2
  have hdenne : 2 * Real.sqrt (x t) ≠ 0 := by
    have hsqrt := Real.sqrt_pos.2 (hpos t ht)
    positivity
  have hquot := hxpp.div hden hdenne
  have hlocal :
      (deriv (fun s => Real.sqrt (x s))) =ᶠ[nhds t]
        (fun s => deriv x s / (2 * Real.sqrt (x s))) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (sqrt_radius_hasDerivAt x (hpos s hs) (hxd s hs)).deriv
  simpa [hfirst.deriv] using hquot.congr_of_eventuallyEq hlocal

theorem sqrt_radius_acceleration_of_energy
    (x : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    {m k Λ H E t : ℝ} (ht : t ∈ U) (hΛ : 0 < Λ)
    (hpos : ∀ s ∈ U, 0 < x s)
    (hxd : ∀ s ∈ U, HasDerivAt x (deriv x s) s)
    (hxpp : HasDerivAt (deriv x) (4 * H^2 * (x t - E)) t)
    (hH : H^2 = Λ / 3) (hE : E = 3 * k / (2 * Λ))
    (henergy : (deriv x t)^2 / 4 =
      m / 3 - k * x t + Λ / 3 * (x t)^2) :
    deriv (deriv (fun s => Real.sqrt (x s))) t /
        Real.sqrt (x t) =
      Λ / 3 - m / (3 * (Real.sqrt (x t))^4) := by
  let a := Real.sqrt (x t)
  have ha : 0 < a := Real.sqrt_pos.2 (hpos t ht)
  have hsq : a^2 = x t := Real.sq_sqrt (le_of_lt (hpos t ht))
  have hfirst := sqrt_radius_hasDerivAt x (hpos t ht) (hxd t ht)
  have hsecond := sqrt_radius_second_hasDerivAt x U hU ht hpos hxd hxpp
  have henergy' :
      (deriv x t)^2 / 4 = m / 3 - k * a^2 + Λ / 3 * a^4 := by
    calc
      (deriv x t)^2 / 4 = m / 3 - k * x t + Λ / 3 * (x t)^2 := henergy
      _ = m / 3 - k * a^2 + Λ / 3 * a^4 := by
        rw [← hsq]
        ring
  rw [hsecond.deriv, hfirst.deriv]
  change ((4 * H^2 * (x t - E) * (2 * a) -
      deriv x t * (2 * (deriv x t / (2 * a)))) /
        (2 * a)^2) / a = Λ / 3 - m / (3 * a^4)
  rw [← hsq]
  exact acceleration_from_squared_radius_algebra m k Λ H E a (deriv x t)
    ha hΛ hH hE henergy'

theorem sqrt_radius_friedmann_of_energy
    (x : ℝ → ℝ) {m k Λ t : ℝ} (hx : 0 < x t)
    (hxd : HasDerivAt x (deriv x t) t)
    (henergy : (deriv x t)^2 / 4 =
      m / 3 - k * x t + Λ / 3 * (x t)^2) :
    (Real.sqrt (x t))^2 *
        (deriv (fun s => Real.sqrt (x s)) t)^2 =
      radiationPotential m k Λ (Real.sqrt (x t)) := by
  have ha := Real.sqrt_pos.2 hx
  have hsq := Real.sq_sqrt (le_of_lt hx)
  have hfirst := sqrt_radius_hasDerivAt x hx hxd
  calc
    (Real.sqrt (x t))^2 *
        (deriv (fun s => Real.sqrt (x s)) t)^2 =
          (deriv x t)^2 / 4 := by
      rw [hfirst.deriv]
      field_simp
      ring
    _ = m / 3 - k * x t + Λ / 3 * (x t)^2 := henergy
    _ = radiationPotential m k Λ (Real.sqrt (x t)) := by
      unfold radiationPotential
      rw [hsq]
      have hfour : (Real.sqrt (x t))^4 = (x t)^2 := by
        calc
          (Real.sqrt (x t))^4 = ((Real.sqrt (x t))^2)^2 := by ring
          _ = (x t)^2 := by rw [hsq]
      rw [hfour]

/-- Positive physical scale factor on the source's bang-starting critical branch. -/
noncomputable def criticalLowerRadiusAt (k Λ tB t : ℝ) : ℝ :=
  Real.sqrt (criticalLowerSquaredRadiusAt k Λ tB t)

/-- Positive physical scale factor on the source's upper critical family. -/
noncomputable def criticalUpperRadius (k Λ C t : ℝ) : ℝ :=
  Real.sqrt (criticalUpperSquaredRadius k Λ C t)

private theorem critical_lower_at_hasDerivAt_actual (k Λ tB t : ℝ) :
    HasDerivAt (criticalLowerSquaredRadiusAt k Λ tB)
      (deriv (criticalLowerSquaredRadiusAt k Λ tB) t) t := by
  have hshift : HasDerivAt (fun s : ℝ => s - tB) 1 t := by
    simpa using (hasDerivAt_id t).sub_const tB
  have hcomp := (critical_lower_hasDerivAt k Λ (t - tB)).comp t hshift
  change HasDerivAt (criticalLowerSquaredRadiusAt k Λ tB) _ t at hcomp
  exact hcomp.differentiableAt.hasDerivAt

private theorem critical_upper_hasDerivAt_actual (k Λ C t : ℝ) :
    HasDerivAt (criticalUpperSquaredRadius k Λ C)
      (deriv (criticalUpperSquaredRadius k Λ C) t) t :=
  (critical_upper_hasDerivAt k Λ C t).differentiableAt.hasDerivAt

theorem critical_lower_radius_friedmann
    {m k Λ tB t : ℝ} (hk : 0 < k) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) (ht : tB < t) :
    (criticalLowerRadiusAt k Λ tB t)^2 *
        (deriv (criticalLowerRadiusAt k Λ tB) t)^2 =
      radiationPotential m k Λ (criticalLowerRadiusAt k Λ tB t) := by
  have hpos := (critical_lower_at_squared_radius_between hk hΛ ht).1
  exact sqrt_radius_friedmann_of_energy
    (criticalLowerSquaredRadiusAt k Λ tB) hpos
    (critical_lower_at_hasDerivAt_actual k Λ tB t)
    (critical_lower_at_squared_radius_energy hΛ hfixed tB t)

theorem critical_upper_radius_friedmann
    {m k Λ C : ℝ} (hk : 0 < k) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) (hC : 0 < C) (t : ℝ) :
    (criticalUpperRadius k Λ C t)^2 *
        (deriv (criticalUpperRadius k Λ C) t)^2 =
      radiationPotential m k Λ (criticalUpperRadius k Λ C t) := by
  exact sqrt_radius_friedmann_of_energy
    (criticalUpperSquaredRadius k Λ C)
    (critical_upper_squared_radius_pos hk hΛ hC t)
    (critical_upper_hasDerivAt_actual k Λ C t)
    (critical_upper_squared_radius_energy hΛ hfixed C t)

theorem critical_lower_radius_acceleration
    {m k Λ tB t : ℝ} (hk : 0 < k) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) (ht : tB < t) :
    deriv (deriv (criticalLowerRadiusAt k Λ tB)) t /
        criticalLowerRadiusAt k Λ tB t =
      Λ / 3 - m / (3 * (criticalLowerRadiusAt k Λ tB t)^4) := by
  apply sqrt_radius_acceleration_of_energy
    (criticalLowerSquaredRadiusAt k Λ tB) (Set.Ioi tB) isOpen_Ioi
    ht hΛ
  · intro s hs
    exact (critical_lower_at_squared_radius_between hk hΛ hs).1
  · intro s _
    exact critical_lower_at_hasDerivAt_actual k Λ tB s
  · exact critical_lower_at_squared_radius_second_hasDerivAt k Λ tB t
  · exact supercritical_H_sq Λ (le_of_lt hΛ)
  · rfl
  · exact critical_lower_at_squared_radius_energy hΛ hfixed tB t

theorem critical_upper_radius_acceleration
    {m k Λ C : ℝ} (hk : 0 < k) (hΛ : 0 < Λ)
    (hfixed : m * Λ = 9 / 4 * k^2) (hC : 0 < C) (t : ℝ) :
    deriv (deriv (criticalUpperRadius k Λ C)) t /
        criticalUpperRadius k Λ C t =
      Λ / 3 - m / (3 * (criticalUpperRadius k Λ C t)^4) := by
  apply sqrt_radius_acceleration_of_energy
    (criticalUpperSquaredRadius k Λ C) Set.univ isOpen_univ
    (Set.mem_univ t) hΛ
  · intro s _
    exact critical_upper_squared_radius_pos hk hΛ hC s
  · intro s _
    exact critical_upper_hasDerivAt_actual k Λ C s
  · exact critical_upper_squared_radius_second_hasDerivAt k Λ C t
  · exact supercritical_H_sq Λ (le_of_lt hΛ)
  · rfl
  · exact critical_upper_squared_radius_energy hΛ hfixed C t

/-- The bang-starting critical radius approaches the finite Einstein-static
radius as proper time tends to infinity. -/
theorem critical_lower_radius_tendsto_static
    {k Λ : ℝ} (hΛ : 0 < Λ) (tB : ℝ) :
    Filter.Tendsto (criticalLowerRadiusAt k Λ tB)
      Filter.atTop (nhds (Real.sqrt (criticalRadiusSq k Λ))) := by
  have hH := supercritical_H_pos hΛ
  have hshift : Filter.Tendsto (fun t : ℝ => t - tB)
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop (b + tB)] with t ht
    linarith
  have hlin : Filter.Tendsto
      (fun t : ℝ => 2 * supercriticalH Λ * (t - tB))
      Filter.atTop Filter.atTop :=
    hshift.const_mul_atTop (by positivity)
  have hexp : Filter.Tendsto
      (fun t : ℝ => Real.exp (-(2 * supercriticalH Λ * (t - tB))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hlin)
  have hsq : Filter.Tendsto (criticalLowerSquaredRadiusAt k Λ tB)
      Filter.atTop (nhds (criticalRadiusSq k Λ)) := by
    have hsub : Filter.Tendsto
        (fun t : ℝ => (1 : ℝ) - Real.exp (-(2 * supercriticalH Λ * (t - tB))))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub hexp)
    have hmul := hsub.const_mul (criticalRadiusSq k Λ)
    convert hmul using 1
    · funext t
      rfl
    · ring
  exact (Real.continuous_sqrt.tendsto _).comp hsq

/-- The upper critical branch approaches the positive static radius only
in the infinite past. -/
theorem critical_upper_radius_tendsto_static_past
    {k Λ C : ℝ} (hΛ : 0 < Λ) :
    Filter.Tendsto (criticalUpperRadius k Λ C)
      Filter.atBot (nhds (Real.sqrt (criticalRadiusSq k Λ))) := by
  have hH := supercritical_H_pos hΛ
  have hlin : Filter.Tendsto (fun t : ℝ => 2 * supercriticalH Λ * t)
      Filter.atBot Filter.atBot :=
    Filter.tendsto_id.const_mul_atBot (by positivity : 0 < 2 * supercriticalH Λ)
  have hexp : Filter.Tendsto (fun t : ℝ =>
      Real.exp (2 * supercriticalH Λ * t)) Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hsq : Filter.Tendsto (criticalUpperSquaredRadius k Λ C)
      Filter.atBot (nhds (criticalRadiusSq k Λ)) := by
    have hconst : Filter.Tendsto (fun _ : ℝ => criticalRadiusSq k Λ)
        Filter.atBot (nhds (criticalRadiusSq k Λ)) := tendsto_const_nhds
    have hsum := hconst.add (hexp.const_mul C)
    have hsum' : Filter.Tendsto
        (fun t : ℝ => criticalRadiusSq k Λ + C * Real.exp (2 * supercriticalH Λ * t))
        Filter.atBot (nhds (criticalRadiusSq k Λ)) := by
      simpa only [mul_zero, add_zero] using hsum
    convert hsum' using 1
    funext t
    rfl
  exact (Real.continuous_sqrt.tendsto _).comp hsq

/-- The upper critical branch has unbounded radius at infinite future
proper time when `C` is positive. -/
theorem critical_upper_radius_tendsto_atTop
    {k Λ C : ℝ} (hΛ : 0 < Λ) (hC : 0 < C) :
    Filter.Tendsto (criticalUpperRadius k Λ C)
      Filter.atTop Filter.atTop := by
  have hH := supercritical_H_pos hΛ
  have hlin : Filter.Tendsto (fun t : ℝ => 2 * supercriticalH Λ * t)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by positivity : 0 < 2 * supercriticalH Λ)
  have hexp : Filter.Tendsto (fun t : ℝ =>
      Real.exp (2 * supercriticalH Λ * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hbig := hexp.const_mul_atTop hC
  have hsum := hbig.atTop_add (tendsto_const_nhds (x := criticalRadiusSq k Λ))
  have hsq : Filter.Tendsto (criticalUpperSquaredRadius k Λ C)
      Filter.atTop Filter.atTop := by
    convert hsum using 1
    funext t
    simp [criticalUpperSquaredRadius]
    ring
  exact Real.tendsto_sqrt_atTop.comp hsq

/-- After any positive proper time on the lower critical branch, conformal
time to the infinite future diverges because the radius stays below a fixed
positive bound. -/
theorem critical_lower_remaining_conformal_duration_diverges
    {k Λ tB t₀ : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (ht₀ : tB < t₀) :
    ¬ IntegrableOn (fun t : ℝ => 1 / criticalLowerRadiusAt k Λ tB t)
        (Set.Ioi t₀) := by
  intro hfin
  let E := criticalRadiusSq k Λ
  let c := 1 / Real.sqrt E
  have hE : 0 < E := by
    dsimp [E, criticalRadiusSq]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Ioi t₀) := by
    apply Integrable.mono' hfin
    · exact measurable_const.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htime : tB < t := lt_trans ht₀ ht
      have hx := critical_lower_at_squared_radius_between hk hΛ htime
      have ha : 0 < criticalLowerRadiusAt k Λ tB t := by
        unfold criticalLowerRadiusAt
        exact Real.sqrt_pos.2 hx.1
      have hub : criticalLowerRadiusAt k Λ tB t ≤ Real.sqrt E := by
        unfold criticalLowerRadiusAt
        exact le_of_lt (Real.sqrt_lt_sqrt (le_of_lt hx.1) hx.2)
      have hrec : c ≤ 1 / criticalLowerRadiusAt k Λ tB t :=
        one_div_le_one_div_of_le ha hub
      rw [Real.norm_eq_abs, abs_of_pos hc]
      exact hrec
  rcases (integrableOn_const_iff (C := c)).mp hconst with hzero | hmeasure
  · have hc0 : c = 0 := by simpa using hzero
    exact (ne_of_gt hc) hc0
  · simp at hmeasure

/-- The upper critical scale factor has an exponential lower bound at every
proper time. -/
theorem critical_upper_reciprocal_bound
    {k Λ C : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (hC : 0 < C)
    (t : ℝ) :
    1 / criticalUpperRadius k Λ C t ≤
      (1 / Real.sqrt C) * Real.exp (-(supercriticalH Λ * t)) := by
  have hE : 0 ≤ criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  have hCroot : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hX := critical_upper_squared_radius_pos hk hΛ hC t
  have ha : 0 < criticalUpperRadius k Λ C t := by
    unfold criticalUpperRadius
    exact Real.sqrt_pos.2 hX
  have hsq : (criticalUpperRadius k Λ C t)^2 =
      criticalUpperSquaredRadius k Λ C t := by
    unfold criticalUpperRadius
    exact Real.sq_sqrt (le_of_lt hX)
  have hexpsq : (Real.exp (supercriticalH Λ * t))^2 =
      Real.exp (2 * supercriticalH Λ * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hlower : Real.sqrt C * Real.exp (supercriticalH Λ * t) ≤
      criticalUpperRadius k Λ C t := by
    have hleft : 0 ≤ Real.sqrt C * Real.exp (supercriticalH Λ * t) := by
      positivity
    have hleftsq :
        (Real.sqrt C * Real.exp (supercriticalH Λ * t))^2 ≤
          (criticalUpperRadius k Λ C t)^2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (le_of_lt hC), hexpsq]
      unfold criticalUpperSquaredRadius
      linarith
    nlinarith
  calc
    1 / criticalUpperRadius k Λ C t ≤
        1 / (Real.sqrt C * Real.exp (supercriticalH Λ * t)) :=
      one_div_le_one_div_of_le (by positivity) hlower
    _ = (1 / Real.sqrt C) * Real.exp (-(supercriticalH Λ * t)) := by
      rw [Real.exp_neg]
      field_simp

/-- The upper critical branch has finite remaining conformal duration from
every finite proper time, despite lacking a bang endpoint. -/
theorem critical_upper_remaining_conformal_duration_finite
    {k Λ C : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (hC : 0 < C)
    (t₀ : ℝ) :
    IntegrableOn (fun t : ℝ => 1 / criticalUpperRadius k Λ C t)
      (Set.Ioi t₀) := by
  have hH := supercritical_H_pos hΛ
  have hbase : IntegrableOn
      (fun t : ℝ => Real.exp (-(supercriticalH Λ) * t))
      (Set.Ioi t₀) :=
    integrableOn_exp_mul_Ioi (by linarith : -(supercriticalH Λ) < 0) t₀
  have hmajorant : IntegrableOn
      (fun t : ℝ => (1 / Real.sqrt C) *
        Real.exp (-(supercriticalH Λ * t))) (Set.Ioi t₀) := by
    simpa only [IntegrableOn, neg_mul] using
      hbase.const_mul (1 / Real.sqrt C)
  apply Integrable.mono' hmajorant
  · have hcont : Continuous (criticalUpperRadius k Λ C) := by
      unfold criticalUpperRadius criticalUpperSquaredRadius
      fun_prop
    exact (measurable_const.div hcont.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have ha := critical_upper_squared_radius_pos hk hΛ hC t
    have hrad : 0 < criticalUpperRadius k Λ C t := by
      unfold criticalUpperRadius
      exact Real.sqrt_pos.2 ha
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hrad)]
    exact critical_upper_reciprocal_bound hk hΛ hC t

end Continuance.ReciprocalRadiation
