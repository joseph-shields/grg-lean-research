import Continuance.OrbitalQuadrupole.TimeSignals
import Continuance.OrbitalQuadrupole.ApsidalForce
import Continuance.OrbitalQuadrupole.OrbitalCoordinates

/-!
# PUB06: secular rates as actual Kepler-time averages

The observable is evaluated at the inverse of the constructed Kepler clock.
The equalities below identify its time average with the previously evaluated
force integrals. They therefore use no supplied clock or rate hypothesis.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

noncomputable def planeForceObservable (Q : Tensor3) (u v n : Vector3)
    (mu a e f : ℝ) : Vector3 :=
  planeProjection n ((1 / orbitMomentum mu a e) •
    (keplerPosition u v a e f ⨯₃ quadrupoleForce Q (keplerPosition u v a e f)))

noncomputable def apsidalForceObservable (Q : Tensor3) (u v : Vector3)
    (mu a e f : ℝ) : ℝ :=
  intrinsicApsidalVelocity u (u ⨯₃ v)
    (eccentricityPerturbationVelocity mu (keplerPosition u v a e f)
      (keplerVelocity u v mu a e f)
      (quadrupoleForce Q (keplerPosition u v a e f))) e

noncomputable def meanPlaneTimeVelocity (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) : Vector3 :=
  fun k => (∫ t in (0 : ℝ)..orbitPeriod mu a,
    orbitTimeSignal mu a e hmu ha he0 he1
      (fun f => planeForceObservable Q u v n mu a e f k) t) / orbitPeriod mu a

noncomputable def meanApsidalTimeRate (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) : ℝ :=
  (∫ t in (0 : ℝ)..orbitPeriod mu a,
    orbitTimeSignal mu a e hmu ha he0 he1
      (apsidalForceObservable Q u v mu a e) t) / orbitPeriod mu a

theorem mean_plane_time_velocity_eq (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    meanPlaneTimeVelocity Q u v n mu a e hmu ha he0 he1 =
      meanPlaneVelocity Q u v n mu a e := by
  ext k
  unfold meanPlaneTimeVelocity meanPlaneVelocity
  rw [orbit_time_signal_integral mu a e hmu ha he0 he1]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro f _
  simp only [planeForceObservable, keplerPosition, planeProjection,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

theorem mean_apsidal_time_rate_eq (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) :
    meanApsidalTimeRate Q u v mu a e hmu ha he0 he1 =
      meanApsidalForce Q u v mu a e := by
  unfold meanApsidalTimeRate meanApsidalForce
  rw [orbit_time_signal_integral mu a e hmu ha he0 he1]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro f _
  unfold apsidalForceObservable
  dsimp only
  rw [intrinsic_apsidal_velocity_eq u v _ e hu huv]
  unfold apsidalForceIntegrand
  ring

/-- The source's two leading secular rates are derived from actual time
signals on the constructed Kepler orbit. -/
theorem kepler_time_averaged_rates (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hsym : Q.transpose = Q) (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    meanPlaneTimeVelocity Q u v (u ⨯₃ v) mu a e hmu ha he0.le he1 =
      modelPlaneRate Q (u ⨯₃ v) (orbitMomentum mu a e) (orbitScale a e) ∧
    meanApsidalTimeRate Q u v mu a e hmu ha he0.le he1 =
      modelApsidalRate Q (u ⨯₃ v) (orbitMomentum mu a e) (orbitScale a e) := by
  have hn : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
    rw [cross_dot_cross, hu, hv, huv]
    simp
  constructor
  · rw [mean_plane_time_velocity_eq]
    exact mean_plane_velocity_eq Q u v (u ⨯₃ v) mu a e hmu ha he0.le he1 hsym
      hu hv hn huv (dot_self_cross u v) (dot_cross_self u v)
  · rw [mean_apsidal_time_rate_eq Q u v mu a e hmu ha he0.le he1 hu huv]
    exact mean_apsidal_force_eq Q u v mu a e hmu ha he0 he1
      hsym htrace hu hv huv

/-- The two measured time-mean channels reconstruct Qn. This is the
leading-order source proposition with explicit conic and tensor hypotheses. -/
theorem kepler_time_normalized_channels (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hsym : Q.transpose = Q) (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    (orbitMomentum mu a e / (2 * orbitScale a e)) •
      ((u ⨯₃ v) ⨯₃ meanPlaneTimeVelocity Q u v (u ⨯₃ v) mu a e
        hmu ha he0.le he1) = planeReadout Q (u ⨯₃ v) ∧
    (-(orbitMomentum mu a e / (3 * orbitScale a e))) *
      meanApsidalTimeRate Q u v mu a e hmu ha he0.le he1 =
      apsidalReadout Q (u ⨯₃ v) ∧
    (orbitMomentum mu a e / (2 * orbitScale a e)) •
      ((u ⨯₃ v) ⨯₃ meanPlaneTimeVelocity Q u v (u ⨯₃ v) mu a e
        hmu ha he0.le he1) +
      ((-(orbitMomentum mu a e / (3 * orbitScale a e))) *
        meanApsidalTimeRate Q u v mu a e hmu ha he0.le he1) • (u ⨯₃ v) =
      Q *ᵥ (u ⨯₃ v) := by
  have hn : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
    rw [cross_dot_cross, hu, hv, huv]
    simp
  have hp := orbit_constants_positive mu a e hmu ha he0.le he1
  have hr := kepler_time_averaged_rates Q u v mu a e hmu ha he0 he1
    hsym htrace hu hv huv
  exact normalized_channels_of_model Q (u ⨯₃ v)
    (meanPlaneTimeVelocity Q u v (u ⨯₃ v) mu a e hmu ha he0.le he1)
    (meanApsidalTimeRate Q u v mu a e hmu ha he0.le he1)
    (orbitMomentum mu a e) (orbitScale a e) hn hp.1.ne' hp.2.ne' hr.1 hr.2

end Continuance.OrbitalQuadrupole
