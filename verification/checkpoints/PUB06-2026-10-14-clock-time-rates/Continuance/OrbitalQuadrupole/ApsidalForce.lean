import Continuance.OrbitalQuadrupole.KeplerKinematics
import Continuance.OrbitalQuadrupole.ApsidalAngularIntegral
import Continuance.OrbitalQuadrupole.SecularPlane

/-!
# PUB06: the literal eccentricity-force apsidal integral

The eccentricity perturbation law is already proved for differentiable
histories. This module evaluates its intrinsic in-plane component on the
explicit Kepler conic, retaining the e>0 observation condition.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

/-- The perturbation velocity derived by eccentricity_vector_hasDerivAt. -/
noncomputable def eccentricityPerturbationVelocity (mu : ℝ)
    (x velocity delta : Vector3) : Vector3 :=
  (1 / mu) • (delta ⨯₃ (x ⨯₃ velocity) + velocity ⨯₃ (x ⨯₃ delta))

theorem orbital_frame_force_projection (u v delta : Vector3)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    v ⬝ᵥ (delta ⨯₃ (u ⨯₃ v)) = -(u ⬝ᵥ delta) := by
  rw [triple_product_permutation, cross_cross_eq_smul_sub_smul, huv, hv]
  simp [dotProduct_comm]

theorem orbital_frame_cross_projection (u v tau : Vector3) :
    v ⬝ᵥ (u ⨯₃ tau) = -((u ⨯₃ v) ⬝ᵥ tau) := by
  rw [triple_product_permutation v u tau, triple_product_permutation u tau v,
    ← cross_anticomm u v, dotProduct_neg, dotProduct_comm tau (u ⨯₃ v)]

theorem kepler_velocity_cross_projection (u v tau : Vector3) (mu a e f : ℝ) :
    v ⬝ᵥ (keplerVelocity u v mu a e f ⨯₃ tau) =
      (mu / orbitMomentum mu a e) * Real.sin f * ((u ⨯₃ v) ⬝ᵥ tau) := by
  simp [keplerVelocity, LinearMap.smul_apply,
    orbital_frame_cross_projection]
  ring

theorem projected_eccentricity_perturbation (u v delta : Vector3) (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    v ⬝ᵥ eccentricityPerturbationVelocity mu (keplerPosition u v a e f)
        (keplerVelocity u v mu a e f) delta =
      (1 / mu) *
        (-orbitMomentum mu a e * (u ⬝ᵥ delta) +
          (mu / orbitMomentum mu a e) * Real.sin f *
            ((u ⨯₃ v) ⬝ᵥ (keplerPosition u v a e f ⨯₃ delta))) := by
  rw [eccentricityPerturbationVelocity,
    kepler_position_cross_velocity u v mu a e f hmu ha he0 he1]
  simp [dotProduct_smul, dotProduct_add, map_smul,
    orbital_frame_force_projection u v delta hv huv,
    kepler_velocity_cross_projection]
  ring

theorem orbital_radial_dot_products (u v : Vector3) (f : ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    u ⬝ᵥ radialDirection u v f = Real.cos f ∧
      v ⬝ᵥ radialDirection u v f = Real.sin f := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huv
  simp [radialDirection, dotProduct_add, dotProduct_smul, hu, hv, huv, hvu]

theorem orbital_quadratic_responses (Q : Tensor3) (u v : Vector3) (f : ℝ)
    (hsym : Q.transpose = Q) :
    u ⬝ᵥ (Q *ᵥ radialDirection u v f) =
      (u ⬝ᵥ (Q *ᵥ u)) * Real.cos f + (u ⬝ᵥ (Q *ᵥ v)) * Real.sin f ∧
    v ⬝ᵥ (Q *ᵥ radialDirection u v f) =
      (u ⬝ᵥ (Q *ᵥ v)) * Real.cos f + (v ⬝ᵥ (Q *ᵥ v)) * Real.sin f ∧
    apsidalReadout Q (radialDirection u v f) =
      (u ⬝ᵥ (Q *ᵥ u)) * Real.cos f ^ 2 +
        2 * (u ⬝ᵥ (Q *ᵥ v)) * Real.cos f * Real.sin f +
          (v ⬝ᵥ (Q *ᵥ v)) * Real.sin f ^ 2 := by
  have hsymdot : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ v) := by
    simpa [hsym] using dotProduct_transpose_mulVec Q v u
  simp [radialDirection, apsidalReadout, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hsymdot]
  constructor
  · ring
  constructor <;> ring

/-- The literal intrinsic apsidal integrand, including the time Jacobian. -/
noncomputable def apsidalForceIntegrand (Q : Tensor3) (u v : Vector3)
    (mu a e f : ℝ) : ℝ :=
  (v ⬝ᵥ eccentricityPerturbationVelocity mu (keplerPosition u v a e f)
      (keplerVelocity u v mu a e f)
      (quadrupoleForce Q (keplerPosition u v a e f))) / e *
    (orbitRadius a e f ^ 2 / orbitMomentum mu a e / orbitPeriod mu a)

theorem apsidal_force_integrand_polynomial (Q : Tensor3) (u v : Vector3)
    (mu a e f : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hsym : Q.transpose = Q)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    apsidalForceIntegrand Q u v mu a e f =
      apsidalAngularPolynomial (u ⬝ᵥ (Q *ᵥ u)) (v ⬝ᵥ (Q *ᵥ v)) (u ⬝ᵥ (Q *ᵥ v))
          e (Real.cos f) (Real.sin f) /
        (e * mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2) := by
  have hh := (orbit_constants_positive mu a e hmu ha he0.le he1).1.ne'
  have hT := (orbit_period_positive mu a hmu ha).ne'
  have hr := orbit_radius_positive a e f ha he0.le he1
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hrad := orbital_radial_dot_products u v f hu hv huv
  have hQ := orbital_quadratic_responses Q u v f hsym
  have hmomentum := orbit_momentum_square mu a e hmu ha he0.le he1
  unfold apsidalForceIntegrand
  rw [projected_eccentricity_perturbation u v _ mu a e f hmu ha he0.le he1 hv huv]
  simp only [keplerPosition]
  rw [quadrupole_torque_on_ray Q (radialDirection u v f) (orbitRadius a e f)
    hr (radial_direction_unit u v f hu hv huv),
    quadrupole_force_on_ray Q (radialDirection u v f) (orbitRadius a e f)
      hr (radial_direction_unit u v f hu hv huv)]
  rw [dotProduct_sub]
  rw [dotProduct_smul (3 / orbitRadius a e f ^ 4) u (Q *ᵥ radialDirection u v f)]
  rw [dotProduct_smul (15 / (2 * orbitRadius a e f ^ 4) * apsidalReadout Q (radialDirection u v f))
    u (radialDirection u v f)]
  rw [dotProduct_smul (3 / orbitRadius a e f ^ 3) (u ⨯₃ v)
    (radialDirection u v f ⨯₃ (Q *ᵥ radialDirection u v f))]
  rw [cross_dot_cross u v (radialDirection u v f) (Q *ᵥ radialDirection u v f)]
  simp only [smul_eq_mul]
  rw [hrad.1, hrad.2, hQ.1, hQ.2.1, hQ.2.2]
  unfold apsidalAngularPolynomial orbitRadius
  field_simp
  linear_combination
    (-(6 : ℝ) * Real.sin f *
      (Real.cos f * ((u ⬝ᵥ (Q *ᵥ v)) * Real.cos f + (v ⬝ᵥ (Q *ᵥ v)) * Real.sin f) -
        Real.sin f * ((u ⬝ᵥ (Q *ᵥ u)) * Real.cos f + (u ⬝ᵥ (Q *ᵥ v)) * Real.sin f))) *
      hmomentum

theorem apsidal_average_coefficient (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    9 * Real.pi / (2 * mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2) =
      3 * orbitScale a e / orbitMomentum mu a e := by
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hT := (orbit_period_positive mu a hmu ha).ne'
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hpow := Real.rpow_pos_of_pos hx (3 / 2 : ℝ)
  have hden : mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2 =
      2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ) * orbitMomentum mu a e := by
    calc
      _ = orbitMomentum mu a e ^ 2 * orbitPeriod mu a * a * (1 - e ^ 2) := by
        rw [orbit_momentum_square mu a e hmu ha he0 he1]
        ring
      _ = (orbitPeriod mu a * orbitMomentum mu a e * a * (1 - e ^ 2)) *
          orbitMomentum mu a e := by ring
      _ = _ := by rw [orbit_time_weight_denominator mu a e hmu ha he0 he1]
  rw [show 2 * mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2 =
      2 * (mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2) by ring, hden]
  unfold orbitScale
  field_simp
  norm_num

/-- Literal mean intrinsic apsidal rate obtained from the perturbing force. -/
noncomputable def meanApsidalForce (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) : ℝ :=
  ∫ f in (0 : ℝ)..(2 * Real.pi), apsidalForceIntegrand Q u v mu a e f

/-- The projected eccentricity-force integral gives the printed intrinsic
apsidal rate in every oriented orthonormal orbital frame, for e>0. -/
theorem mean_apsidal_force_eq (Q : Tensor3) (u v : Vector3) (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hsym : Q.transpose = Q) (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    meanApsidalForce Q u v mu a e =
      modelApsidalRate Q (u ⨯₃ v) (orbitMomentum mu a e) (orbitScale a e) := by
  have hn : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
    rw [cross_dot_cross, hu, hv, huv]
    simp
  have hframe := orthonormal_orbital_frame_identity u v (u ⨯₃ v)
    hu hv hn huv (dot_self_cross u v) (dot_cross_self u v)
  have hsum : (u ⬝ᵥ (Q *ᵥ u)) + (v ⬝ᵥ (Q *ᵥ v)) =
      -apsidalReadout Q (u ⨯₃ v) := by
    have h := trace_free_plane_contraction Q u v (u ⨯₃ v) htrace hframe
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h ⊢
    linear_combination h
  unfold meanApsidalForce
  simp_rw [apsidal_force_integrand_polynomial Q u v mu a e _ hmu ha he0 he1
    hsym hu hv huv]
  rw [intervalIntegral.integral_div, apsidal_angular_polynomial_integral]
  have hcoefficient := apsidal_average_coefficient mu a e hmu ha he0.le he1
  calc
    _ = (9 * Real.pi / (2 * mu * orbitPeriod mu a * (a * (1 - e ^ 2)) ^ 2)) *
        ((u ⬝ᵥ (Q *ᵥ u)) + (v ⬝ᵥ (Q *ᵥ v))) := by
      field_simp
    _ = _ := by rw [hcoefficient, hsum]; simp [modelApsidalRate]

/-- Both normalized channels are now assembled from the literal force
integrals. There are no supplied secular-rate hypotheses here. Actual
clock construction and the Euler-angle interpretation remain separate. -/
theorem force_averaged_normalized_channels (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1)
    (hsym : Q.transpose = Q) (htrace : Q.trace = 0)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    (orbitMomentum mu a e / (2 * orbitScale a e)) •
      ((u ⨯₃ v) ⨯₃ meanPlaneVelocity Q u v (u ⨯₃ v) mu a e) = planeReadout Q (u ⨯₃ v) ∧
    (-(orbitMomentum mu a e / (3 * orbitScale a e))) * meanApsidalForce Q u v mu a e =
      apsidalReadout Q (u ⨯₃ v) ∧
    (orbitMomentum mu a e / (2 * orbitScale a e)) •
      ((u ⨯₃ v) ⨯₃ meanPlaneVelocity Q u v (u ⨯₃ v) mu a e) +
      ((-(orbitMomentum mu a e / (3 * orbitScale a e))) * meanApsidalForce Q u v mu a e) •
        (u ⨯₃ v) = Q *ᵥ (u ⨯₃ v) := by
  have hn : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
    rw [cross_dot_cross, hu, hv, huv]
    simp
  have hp := orbit_constants_positive mu a e hmu ha he0.le he1
  exact normalized_channels_of_model Q (u ⨯₃ v)
    (meanPlaneVelocity Q u v (u ⨯₃ v) mu a e) (meanApsidalForce Q u v mu a e)
    (orbitMomentum mu a e) (orbitScale a e) hn hp.1.ne' hp.2.ne'
    (mean_plane_velocity_eq Q u v (u ⨯₃ v) mu a e hmu ha he0.le he1 hsym
      hu hv hn huv (dot_self_cross u v) (dot_cross_self u v))
    (mean_apsidal_force_eq Q u v mu a e hmu ha he0 he1 hsym htrace hu hv huv)

end Continuance.OrbitalQuadrupole
