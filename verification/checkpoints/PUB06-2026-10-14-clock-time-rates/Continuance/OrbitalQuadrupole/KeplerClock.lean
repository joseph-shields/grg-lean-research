import Continuance.OrbitalQuadrupole.EccentricAnomaly
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PUB06: a constructed one-orbit Kepler clock

The interior anomaly clock has positive derivative r²/h. Endpoint limits
give the actual start and period, without assuming a clock or its values.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix Filter Set MeasureTheory
open scoped Topology

theorem eccentric_anomaly_right_limit (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    Tendsto (eccentricAnomalyInterior e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hscont : Continuous (fun f : ℝ => Real.sin (f / 2)) := by fun_prop
  have hncont : Continuous (fun f : ℝ => eccentricStretch e * Real.cos (f / 2)) := by fun_prop
  have hs0 : Tendsto (fun f : ℝ => Real.sin (f / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hscont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hspos : ∀ᶠ f in 𝓝[>] (0 : ℝ), 0 < Real.sin (f / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds]
      with f hf0 hf1
    change 0 < f at hf0
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : Tendsto (fun f : ℝ => Real.sin (f / 2)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs0, hspos⟩
  have hn : Tendsto (fun f : ℝ => eccentricStretch e * Real.cos (f / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (eccentricStretch e)) := by
    simpa using (hncont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun f : ℝ => eccentricStretch e * Real.cos (f / 2) / Real.sin (f / 2))
      (𝓝[>] (0 : ℝ)) atTop := by
    simpa [div_eq_mul_inv] using hn.pos_mul_atTop
      (eccentric_stretch_positive e he0 he1) (tendsto_inv_nhdsGT_zero.comp hs)
  have ha := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hy
  have h : Tendsto (fun f : ℝ => Real.pi - 2 *
      Real.arctan (eccentricStretch e * Real.cos (f / 2) / Real.sin (f / 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi - 2 * (Real.pi / 2))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ha)
  have hzero : Real.pi - 2 * (Real.pi / 2) = 0 := by ring
  rw [hzero] at h
  exact h

theorem eccentric_anomaly_left_limit (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    Tendsto (eccentricAnomalyInterior e) (𝓝[<] (2 * Real.pi)) (𝓝 (2 * Real.pi)) := by
  have hscont : Continuous (fun f : ℝ => Real.sin (f / 2)) := by fun_prop
  have hncont : Continuous (fun f : ℝ => eccentricStretch e * Real.cos (f / 2)) := by fun_prop
  have hs0 : Tendsto (fun f : ℝ => Real.sin (f / 2)) (𝓝[<] (2 * Real.pi)) (𝓝 0) := by
    simpa using (hscont.tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds
  have hspos : ∀ᶠ f in 𝓝[<] (2 * Real.pi), 0 < Real.sin (f / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (lt_mem_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds]
      with f hf1 hf0
    change f < 2 * Real.pi at hf1
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : Tendsto (fun f : ℝ => Real.sin (f / 2)) (𝓝[<] (2 * Real.pi)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs0, hspos⟩
  have hn : Tendsto (fun f : ℝ => eccentricStretch e * Real.cos (f / 2))
      (𝓝[<] (2 * Real.pi)) (𝓝 (-eccentricStretch e)) := by
    simpa using (hncont.tendsto (2 * Real.pi)).mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun f : ℝ => eccentricStretch e * Real.cos (f / 2) / Real.sin (f / 2))
      (𝓝[<] (2 * Real.pi)) atBot := by
    simpa [div_eq_mul_inv] using hn.neg_mul_atTop
      (neg_lt_zero.mpr (eccentric_stretch_positive e he0 he1)) (tendsto_inv_nhdsGT_zero.comp hs)
  have ha := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hy
  have h : Tendsto (fun f : ℝ => Real.pi - 2 *
      Real.arctan (eccentricStretch e * Real.cos (f / 2) / Real.sin (f / 2)))
      (𝓝[<] (2 * Real.pi)) (𝓝 (Real.pi - 2 * (-(Real.pi / 2)))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul ha)
  have hend : Real.pi - 2 * (-(Real.pi / 2)) = 2 * Real.pi := by ring
  rw [hend] at h
  exact h

theorem kepler_clock_interior_right_limit (mu a e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    Tendsto (keplerClockInterior mu a e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hE := eccentric_anomaly_right_limit e he0 he1
  have hs := (Real.continuous_sin.tendsto 0).comp hE
  have h : Tendsto (fun f => Real.sqrt (a ^ 3 / mu) *
      (eccentricAnomalyInterior e f - e * Real.sin (eccentricAnomalyInterior e f)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (a ^ 3 / mu) * (0 - e * Real.sin 0))) :=
    tendsto_const_nhds.mul (hE.sub (tendsto_const_nhds.mul hs))
  have hz : Real.sqrt (a ^ 3 / mu) * (0 - e * Real.sin 0) = 0 := by simp
  rw [hz] at h
  exact h

theorem kepler_clock_interior_left_limit (mu a e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    Tendsto (keplerClockInterior mu a e) (𝓝[<] (2 * Real.pi)) (𝓝 (orbitPeriod mu a)) := by
  have hE := eccentric_anomaly_left_limit e he0 he1
  have hs := (Real.continuous_sin.tendsto (2 * Real.pi)).comp hE
  have h : Tendsto (fun f => Real.sqrt (a ^ 3 / mu) *
      (eccentricAnomalyInterior e f - e * Real.sin (eccentricAnomalyInterior e f)))
      (𝓝[<] (2 * Real.pi))
      (𝓝 (Real.sqrt (a ^ 3 / mu) * (2 * Real.pi - e * Real.sin (2 * Real.pi)))) :=
    tendsto_const_nhds.mul (hE.sub (tendsto_const_nhds.mul hs))
  have hval : Real.sqrt (a ^ 3 / mu) * (2 * Real.pi - e * Real.sin (2 * Real.pi)) =
      orbitPeriod mu a := by
    simp [orbitPeriod, Real.sin_two_mul]
    ring
  rw [hval] at h
  exact h

/-- A clock for one complete orbit. The definition is constant outside
the closed anomaly interval; all orbit statements use [0,2π]. -/
noncomputable def keplerClock (mu a e f : ℝ) : ℝ :=
  if f ≤ 0 then 0 else if 2 * Real.pi ≤ f then orbitPeriod mu a
    else keplerClockInterior mu a e f

theorem kepler_clock_start (mu a e : ℝ) : keplerClock mu a e 0 = 0 := by
  simp [keplerClock]

theorem kepler_clock_end (mu a e : ℝ) :
    keplerClock mu a e (2 * Real.pi) = orbitPeriod mu a := by
  simp [keplerClock, show ¬2 * Real.pi ≤ 0 by linarith [Real.pi_pos]]

theorem kepler_clock_hasDerivAt (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hf0 : 0 < f) (hf1 : f < 2 * Real.pi) :
    HasDerivAt (keplerClock mu a e) (orbitRadius a e f ^ 2 / orbitMomentum mu a e) f := by
  have heq : keplerClock mu a e =ᶠ[𝓝 f] keplerClockInterior mu a e := by
    filter_upwards [Ioo_mem_nhds hf0 hf1] with y hy
    simp [keplerClock, not_le.mpr hy.1, not_le.mpr hy.2]
  exact (kepler_clock_interior_hasDerivAt mu a e f hmu ha he0 he1 hf0 hf1).congr_of_eventuallyEq heq

theorem kepler_clock_continuousOn (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    ContinuousOn (keplerClock mu a e) (Icc 0 (2 * Real.pi)) := by
  intro f hf
  by_cases hstart : f = 0
  · subst f
    have heq : keplerClock mu a e =ᶠ[𝓝[>] (0 : ℝ)] keplerClockInterior mu a e := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds]
        with y hy0 hy1
      change 0 < y at hy0
      simp [keplerClock, not_le.mpr hy0, not_le.mpr hy1]
    have hright : ContinuousWithinAt (keplerClock mu a e) (Ioi 0) 0 := by
      change Tendsto (keplerClock mu a e) (𝓝[>] (0 : ℝ)) (𝓝 (keplerClock mu a e 0))
      rw [kepler_clock_start]
      exact Tendsto.congr' heq.symm (kepler_clock_interior_right_limit mu a e he0 he1)
    exact (continuousWithinAt_Ioi_iff_Ici.mp hright).mono (fun _ h => h.1)
  by_cases hend : f = 2 * Real.pi
  · subst f
    have heq : keplerClock mu a e =ᶠ[𝓝[<] (2 * Real.pi)] keplerClockInterior mu a e := by
      filter_upwards [self_mem_nhdsWithin,
        (lt_mem_nhds (show (0 : ℝ) < 2 * Real.pi by positivity)).filter_mono nhdsWithin_le_nhds]
        with y hy1 hy0
      change y < 2 * Real.pi at hy1
      simp [keplerClock, not_le.mpr hy0, not_le.mpr hy1]
    have hleft : ContinuousWithinAt (keplerClock mu a e) (Iio (2 * Real.pi)) (2 * Real.pi) := by
      change Tendsto (keplerClock mu a e) (𝓝[<] (2 * Real.pi))
        (𝓝 (keplerClock mu a e (2 * Real.pi)))
      rw [kepler_clock_end]
      exact Tendsto.congr' heq.symm (kepler_clock_interior_left_limit mu a e he0 he1)
    exact (continuousWithinAt_Iio_iff_Iic.mp hleft).mono (fun _ h => h.2)
  exact (kepler_clock_hasDerivAt mu a e f hmu ha he0 he1
    (lt_of_le_of_ne hf.1 (Ne.symm hstart)) (lt_of_le_of_ne hf.2 hend)).continuousAt.continuousWithinAt

theorem kepler_jacobian_continuous (mu a e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    Continuous (fun f => orbitRadius a e f ^ 2 / orbitMomentum mu a e) := by
  have hrad : Continuous (orbitRadius a e) := by
    unfold orbitRadius
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro f
    have hp : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
    exact hp.ne'
  exact (hrad.pow 2).div_const _

theorem kepler_jacobian_positive (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < orbitRadius a e f ^ 2 / orbitMomentum mu a e := by
  exact div_pos (sq_pos_of_pos (orbit_radius_positive a e f ha he0 he1))
    (orbit_constants_positive mu a e hmu ha he0 he1).1

/-- Time advances strictly throughout the complete orbit. -/
theorem kepler_clock_strictMonoOn (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    StrictMonoOn (keplerClock mu a e) (Icc 0 (2 * Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (2 * Real.pi))
    (kepler_clock_continuousOn mu a e hmu ha he0 he1)
  intro f hf
  rw [interior_Icc] at hf
  rw [(kepler_clock_hasDerivAt mu a e f hmu ha he0 he1 hf.1 hf.2).deriv]
  exact kepler_jacobian_positive mu a e f hmu ha he0 he1

/-- The actual elapsed time integral equals the source period. -/
theorem kepler_jacobian_integral (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    (∫ f in (0 : ℝ)..(2 * Real.pi), orbitRadius a e f ^ 2 / orbitMomentum mu a e) =
      orbitPeriod mu a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    (kepler_clock_continuousOn mu a e hmu ha he0 he1)
    (fun f hf => kepler_clock_hasDerivAt mu a e f hmu ha he0 he1 hf.1 hf.2)
    ((kepler_jacobian_continuous mu a e he0 he1).intervalIntegrable 0 (2 * Real.pi)),
    kepler_clock_end, kepler_clock_start, sub_zero]

/-- Actual time substitution with the constructed clock. No clock
derivative or endpoint values are supplied as hypotheses. -/
theorem kepler_clock_time_substitution (mu a e : ℝ) (density : ℝ → ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    (∫ f in (0 : ℝ)..(2 * Real.pi),
      density (keplerClock mu a e f) * (orbitRadius a e f ^ 2 / orbitMomentum mu a e)) =
        ∫ t in (0 : ℝ)..orbitPeriod mu a, density t := by
  have hbound : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hc : ContinuousOn (keplerClock mu a e) (uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le hbound]
    exact kepler_clock_continuousOn mu a e hmu ha he0 he1
  have hderiv : ∀ f ∈ Ioo (min (0 : ℝ) (2 * Real.pi)) (max (0 : ℝ) (2 * Real.pi)),
      HasDerivAt (keplerClock mu a e) (orbitRadius a e f ^ 2 / orbitMomentum mu a e) f := by
    simpa [min_eq_left hbound, max_eq_right hbound] using
      (fun f (hf : f ∈ Ioo (0 : ℝ) (2 * Real.pi)) =>
        kepler_clock_hasDerivAt mu a e f hmu ha he0 he1 hf.1 hf.2)
  have hpos : ∀ f ∈ Ioo (min (0 : ℝ) (2 * Real.pi)) (max (0 : ℝ) (2 * Real.pi)),
      0 ≤ orbitRadius a e f ^ 2 / orbitMomentum mu a e :=
    fun f _ => (kepler_jacobian_positive mu a e f hmu ha he0 he1).le
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := density) hc hderiv hpos
  simpa [Function.comp_apply, kepler_clock_start, kepler_clock_end] using h

end Continuance.OrbitalQuadrupole
