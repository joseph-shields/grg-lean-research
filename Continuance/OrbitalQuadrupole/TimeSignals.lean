import Continuance.OrbitalQuadrupole.KeplerClock
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Defs

/-!
# PUB06: time-coordinate signals on a complete Kepler orbit

The constructed clock is a homeomorphism between the anomaly and time
intervals. Every continuous anomaly observable therefore has an actual
time signal, with its matching identity proved rather than assumed.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix Filter Set MeasureTheory
open scoped Topology

theorem kepler_clock_maps_interval (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (f : ℝ) (hf : f ∈ Icc 0 (2 * Real.pi)) :
    keplerClock mu a e f ∈ Icc 0 (orbitPeriod mu a) := by
  have hm := (kepler_clock_strictMonoOn mu a e hmu ha he0 he1).monotoneOn
  have hstart : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have hend : 2 * Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  constructor
  · simpa [kepler_clock_start] using hm hstart hf hf.1
  · simpa [kepler_clock_end] using hm hf hend hf.2

noncomputable def clockIntervalMap (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    Icc (0 : ℝ) (2 * Real.pi) → Icc (0 : ℝ) (orbitPeriod mu a) :=
  fun f => ⟨keplerClock mu a e f, kepler_clock_maps_interval mu a e hmu ha he0 he1 f f.property⟩

theorem clock_interval_map_continuous (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    Continuous (clockIntervalMap mu a e hmu ha he0 he1) := by
  apply Continuous.subtype_mk
  exact (kepler_clock_continuousOn mu a e hmu ha he0 he1).domRestrict

theorem clock_interval_map_bijective (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    Function.Bijective (clockIntervalMap mu a e hmu ha he0 he1) := by
  constructor
  · intro f g h
    apply Subtype.ext
    exact (kepler_clock_strictMonoOn mu a e hmu ha he0 he1).injOn f.property g.property
      (congrArg Subtype.val h)
  · intro t
    have himage := (kepler_clock_continuousOn mu a e hmu ha he0 he1).image_Icc_of_monotoneOn
      (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      (kepler_clock_strictMonoOn mu a e hmu ha he0 he1).monotoneOn
    rw [kepler_clock_start, kepler_clock_end] at himage
    have ht : (t : ℝ) ∈ keplerClock mu a e '' Icc (0 : ℝ) (2 * Real.pi) := by
      rw [himage]
      exact t.property
    rcases ht with ⟨f, hf, hft⟩
    exact ⟨⟨f, hf⟩, Subtype.ext hft⟩

/-- Continuous time/anomaly conversion on the complete closed orbit. -/
noncomputable def clockIntervalHomeomorph (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    Icc (0 : ℝ) (2 * Real.pi) ≃ₜ Icc (0 : ℝ) (orbitPeriod mu a) :=
  (Equiv.ofBijective (clockIntervalMap mu a e hmu ha he0 he1)
    (clock_interval_map_bijective mu a e hmu ha he0 he1)).toHomeomorphOfContinuousClosed
      (clock_interval_map_continuous mu a e hmu ha he0 he1)
      (by
        intro S hS
        exact (hS.isCompact.image (clock_interval_map_continuous mu a e hmu ha he0 he1)).isClosed)

theorem clock_interval_homeomorph_value (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (f : Icc (0 : ℝ) (2 * Real.pi)) :
    ((clockIntervalHomeomorph mu a e hmu ha he0 he1) f : ℝ) = keplerClock mu a e f := rfl

/-- Time signal for a supplied anomaly observable. Values outside the
observation interval are zero; only [0,T] is used in orbit statements. -/
noncomputable def orbitTimeSignal (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (observable : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) (orbitPeriod mu a) then
    observable (((clockIntervalHomeomorph mu a e hmu ha he0 he1).symm ⟨t, ht⟩) : ℝ)
  else 0

theorem orbit_time_signal_matches (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (observable : ℝ → ℝ) (f : ℝ) (hf : f ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    orbitTimeSignal mu a e hmu ha he0 he1 observable (keplerClock mu a e f) = observable f := by
  have ht := kepler_clock_maps_interval mu a e hmu ha he0 he1 f hf
  unfold orbitTimeSignal
  rw [dite_eq_left ht]
  have hclock : (⟨keplerClock mu a e f, ht⟩ : Icc (0 : ℝ) (orbitPeriod mu a)) =
      (clockIntervalHomeomorph mu a e hmu ha he0 he1) ⟨f, hf⟩ := by
    apply Subtype.ext
    rfl
  rw [hclock, Homeomorph.symm_apply_apply]

theorem orbit_time_signal_continuousOn (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (observable : ℝ → ℝ) (ho : Continuous observable) :
    ContinuousOn (orbitTimeSignal mu a e hmu ha he0 he1 observable)
      (Icc (0 : ℝ) (orbitPeriod mu a)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Icc (0 : ℝ) (orbitPeriod mu a) =>
    orbitTimeSignal mu a e hmu ha he0 he1 observable t)
  have heq : (fun t : Icc (0 : ℝ) (orbitPeriod mu a) =>
      orbitTimeSignal mu a e hmu ha he0 he1 observable t) =
      (fun t => observable (((clockIntervalHomeomorph mu a e hmu ha he0 he1).symm t) : ℝ)) := by
    funext t
    simp [orbitTimeSignal, t.property]
  rw [heq]
  exact ho.comp (continuous_subtype_val.comp
    (clockIntervalHomeomorph mu a e hmu ha he0 he1).symm.continuous)

/-- The actual time integral of the constructed observable signal equals
the anomaly integral with its proved physical Jacobian. -/
theorem orbit_time_signal_integral (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (observable : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..orbitPeriod mu a, orbitTimeSignal mu a e hmu ha he0 he1 observable t) =
      ∫ f in (0 : ℝ)..(2 * Real.pi),
        observable f * (orbitRadius a e f ^ 2 / orbitMomentum mu a e) := by
  rw [← kepler_clock_time_substitution mu a e _ hmu ha he0 he1]
  apply intervalIntegral.integral_congr
  intro f hf
  dsimp only
  rw [uIcc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at hf
  rw [orbit_time_signal_matches mu a e hmu ha he0 he1 observable f hf]

end Continuance.OrbitalQuadrupole
