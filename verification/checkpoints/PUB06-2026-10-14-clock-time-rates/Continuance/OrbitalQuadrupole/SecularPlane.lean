import Continuance.OrbitalQuadrupole.QuadrupoleForce

/-!
# PUB06: deriving the secular plane rate from the exterior force

The literal torque integral is evaluated using the checked radial moment.
Symmetry is used to eliminate its isotropic contribution. No secular rate
is supplied as a hypothesis in the result below.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

/-- Coefficient tensor for one coordinate of w × Qw. It need not be
symmetric; only its quadratic form enters the radial integration. -/
def crossQuadraticTensor (Q : Tensor3) (k : Fin 3) : Tensor3 :=
  ![(![(0 : Vector3), Q 2, -(Q 1)] : Tensor3),
    (![-(Q 2), (0 : Vector3), Q 0] : Tensor3),
    (![Q 1, -(Q 0), (0 : Vector3)] : Tensor3)] k

theorem cross_quadratic_tensor_response (Q : Tensor3) (w : Vector3) (k : Fin 3) :
    apsidalReadout (crossQuadraticTensor Q k) w = (w ⨯₃ (Q *ᵥ w)) k := by
  fin_cases k <;>
    simp [crossQuadraticTensor, apsidalReadout, cross_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;>
    ring

theorem cross_quadratic_tensor_trace (Q : Tensor3) (hsym : Q.transpose = Q)
    (k : Fin 3) : (crossQuadraticTensor Q k).trace = 0 := by
  have hsym' (i j : Fin 3) : Q i j = Q j i := by
    have h := congrArg (fun M : Tensor3 => M j i) hsym
    simpa [Matrix.transpose] using h
  rw [Matrix.trace_fin_three]
  fin_cases k <;>
    simp [crossQuadraticTensor,
      hsym' 2 1, hsym' 0 2, hsym' 1 0]

/-- Averaged angular-momentum torque divided by the fixed leading h.
Actual normal velocity also removes the longitudinal torque; the checked
average below has zero longitudinal component. -/
noncomputable def meanTorqueOverMomentum (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) : Vector3 :=
  fun k => ∫ f in (0 : ℝ)..(2 * Real.pi),
    ((orbitRadius a e f • radialDirection u v f) ⨯₃
      quadrupoleForce Q (orbitRadius a e f • radialDirection u v f)) k /
        orbitMomentum mu a e *
      (orbitRadius a e f ^ 2 / orbitMomentum mu a e / orbitPeriod mu a)

/-- The literal torque entry is a fixed multiple of the potential
integral for its coefficient tensor. This binds the averaging proof to
the actual force, rather than defining its answer as a secular formula. -/
theorem mean_torque_entry_eq_potential (Q : Tensor3) (u v : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (k : Fin 3) :
    meanTorqueOverMomentum Q u v mu a e k =
      (-2 / orbitMomentum mu a e) *
        meanPotentialIntegral (crossQuadraticTensor Q k) u v mu a e := by
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  unfold meanTorqueOverMomentum meanPotentialIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro f _
  dsimp only
  rw [quadrupole_torque_on_ray Q (radialDirection u v f) (orbitRadius a e f)
    (orbit_radius_positive a e f ha he0 he1)
    (radial_direction_unit u v f hu hv huv)]
  change _ = (-2 / orbitMomentum mu a e) *
    (-(3 : ℝ) / 2 * apsidalReadout (crossQuadraticTensor Q k) (radialDirection u v f) * _)
  rw [cross_quadratic_tensor_response]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hh]

/-- For every symmetric tensor and orthonormal orbital frame, the
averaged physical torque gives the source plane-rate formula. -/
theorem mean_torque_over_momentum_eq (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hsym : Q.transpose = Q)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    meanTorqueOverMomentum Q u v mu a e =
      modelPlaneRate Q n (orbitMomentum mu a e) (orbitScale a e) := by
  ext k
  rw [mean_torque_entry_eq_potential Q u v mu a e hmu ha he0 he1 hu hv huv k,
    mean_potential_integral_eq (crossQuadraticTensor Q k) u v n mu a e
      hmu ha he0 he1 (cross_quadratic_tensor_trace Q hsym k) hu hv hn huv hun hvn,
    cross_quadratic_tensor_response]
  simp [modelPlaneRate, Pi.smul_apply, smul_eq_mul]
  ring

theorem mean_torque_over_momentum_tangent (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hsym : Q.transpose = Q)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    n ⬝ᵥ meanTorqueOverMomentum Q u v mu a e = 0 := by
  rw [mean_torque_over_momentum_eq Q u v n mu a e hmu ha he0 he1
    hsym hu hv hn huv hun hvn]
  simp [modelPlaneRate, dotProduct_smul]

/-- The fixed transverse projection commutes with the actual component
integrals of every continuous three-vector history. -/
theorem plane_projection_interval_integral (n : Vector3) (F : ℝ → Vector3)
    (hF : Continuous F) (a b : ℝ) :
    (fun i => ∫ s in a..b, planeProjection n (F s) i) =
      planeProjection n (fun i => ∫ s in a..b, F s i) := by
  have hdot : Continuous (fun s => n ⬝ᵥ F s) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  ext i
  change (∫ s in a..b, F s i - (n ⬝ᵥ F s) * n i) =
    (∫ s in a..b, F s i) - (∑ j : Fin 3, n j * (∫ s in a..b, F s j)) * n i
  have hi : IntervalIntegrable (fun s => F s i) volume a b := by
    exact ((continuous_apply i).comp hF).intervalIntegrable a b
  have hl : IntervalIntegrable (fun s => (n ⬝ᵥ F s) * n i) volume a b :=
    (hdot.mul_const (n i)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi hl,
    intervalIntegral.integral_mul_const]
  congr 2
  change (∫ s in a..b, ∑ j : Fin 3, n j * F s j) = _
  have hj (j : Fin 3) : IntervalIntegrable (fun s => n j * F s j) volume a b := by
    exact (((continuous_apply j).comp hF).const_mul (n j)).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => hj j)]
  apply Finset.sum_congr rfl
  intro j _
  exact intervalIntegral.integral_const_mul _ _

/-- Literal mean normal-direction velocity: the instantaneous longitudinal
torque is removed before integration, as required by normalization. -/
noncomputable def meanPlaneVelocity (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) : Vector3 :=
  fun k => ∫ f in (0 : ℝ)..(2 * Real.pi),
    planeProjection n (fun j =>
      ((orbitRadius a e f • radialDirection u v f) ⨯₃
        quadrupoleForce Q (orbitRadius a e f • radialDirection u v f)) j /
          orbitMomentum mu a e *
        (orbitRadius a e f ^ 2 / orbitMomentum mu a e / orbitPeriod mu a)) k

/-- Averaging the normalized direction derivative gives the printed
plane rate; zero averaged longitudinal torque is derived, not assumed. -/
theorem mean_plane_velocity_eq (Q : Tensor3) (u v n : Vector3)
    (mu a e : ℝ) (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hsym : Q.transpose = Q)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (huv : u ⬝ᵥ v = 0) (hun : u ⬝ᵥ n = 0) (hvn : v ⬝ᵥ n = 0) :
    meanPlaneVelocity Q u v n mu a e =
      modelPlaneRate Q n (orbitMomentum mu a e) (orbitScale a e) := by
  let F : ℝ → Vector3 := fun f j =>
    ((orbitRadius a e f • radialDirection u v f) ⨯₃
      quadrupoleForce Q (orbitRadius a e f • radialDirection u v f)) j /
        orbitMomentum mu a e *
      (orbitRadius a e f ^ 2 / orbitMomentum mu a e / orbitPeriod mu a)
  have heq (f : ℝ) (j : Fin 3) : F f j =
      (3 / orbitMomentum mu a e) * (radialDirection u v f ⨯₃ (Q *ᵥ radialDirection u v f)) j *
        ((1 + e * Real.cos f) /
          (2 * Real.pi * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ))) := by
    dsimp [F]
    rw [quadrupole_torque_on_ray Q (radialDirection u v f) (orbitRadius a e f)
      (orbit_radius_positive a e f ha he0 he1) (radial_direction_unit u v f hu hv huv),
      ← orbit_radial_time_weight mu a e f hmu ha he0 he1]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    simp_rw [heq]
    simp only [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases j <;> unfold radialDirection <;> fun_prop
  change (fun i => ∫ s in (0 : ℝ)..(2 * Real.pi), planeProjection n (F s) i) = _
  rw [plane_projection_interval_integral n F hF]
  change planeProjection n (meanTorqueOverMomentum Q u v mu a e) = _
  rw [planeProjection, mean_torque_over_momentum_tangent Q u v n mu a e hmu ha he0 he1
    hsym hu hv hn huv hun hvn]
  simp only [zero_smul, sub_zero]
  exact mean_torque_over_momentum_eq Q u v n mu a e hmu ha he0 he1
    hsym hu hv hn huv hun hvn

end Continuance.OrbitalQuadrupole
