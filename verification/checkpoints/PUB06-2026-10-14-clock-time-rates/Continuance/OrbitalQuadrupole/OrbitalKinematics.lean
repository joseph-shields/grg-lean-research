import Continuance.OrbitalQuadrupole.QuadrupoleForce
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# PUB06: normal and eccentricity-vector kinematics

The derivative identities hold for actual differentiable histories.
Position/velocity and Newton acceleration hypotheses are explicit; no
secular plane or apsidal rate is assumed.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

/-- Unit direction with the Euclidean radius computed from the dot product. -/
noncomputable def unitDirection (x : Vector3) : Vector3 :=
  fun i => x i / Real.sqrt (x ⬝ᵥ x)

/-- Dot-product differentiation for three-vector histories. -/
theorem dot_product_hasDerivAt (f g : ℝ → Vector3) (f' g' : Vector3) (t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hasDerivAt_pi.mp hf) i).mul ((hasDerivAt_pi.mp hg) i))
  convert h using 1
  · rfl
  · simp [dotProduct, Finset.sum_add_distrib]

/-- Cross-product differentiation, derived in coordinates from scalar
product rules. -/
theorem cross_product_hasDerivAt (f g : ℝ → Vector3) (f' g' : Vector3) (t : ℝ)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s ⨯₃ g s) (f' ⨯₃ g t + f t ⨯₃ g') t := by
  apply hasDerivAt_pi.mpr
  intro k
  let p : Fin 3 → Fin 3 := ![1, 2, 0]
  let q : Fin 3 → Fin 3 := ![2, 0, 1]
  have h := (((hasDerivAt_pi.mp hf) (p k)).mul ((hasDerivAt_pi.mp hg) (q k))).sub
    (((hasDerivAt_pi.mp hf) (q k)).mul ((hasDerivAt_pi.mp hg) (p k)))
  convert h using 1
  · funext s
    fin_cases k <;> simp [p, q, cross_apply]
  · fin_cases k <;> simp [p, q, cross_apply, Pi.add_apply] <;> ring

/-- The derivative of the actual Euclidean radius at a positive-radius ray. -/
theorem radius_hasDerivAt (X : ℝ → Vector3) (V w : Vector3) (r t : ℝ)
    (hX : HasDerivAt X V t) (hx : X t = r • w)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    HasDerivAt (fun s => Real.sqrt (X s ⬝ᵥ X s)) (w ⬝ᵥ V) t := by
  have hlength : X t ⬝ᵥ X t = r ^ 2 := by
    rw [hx]
    simp [smul_dotProduct, dotProduct_smul, hw]
    ring
  have hdot := dot_product_hasDerivAt X X V V t hX hX
  convert hdot.sqrt (by rw [hlength]; positivity) using 1
  rw [hlength, Real.sqrt_sq hr.le, hx]
  simp [smul_dotProduct, dotProduct_smul, dotProduct_comm V w]
  field_simp
  ring

/-- Normalizing a differentiable vector removes its longitudinal
velocity. This is the actual normal-direction derivative formula. -/
theorem unit_direction_hasDerivAt (X : ℝ → Vector3) (V w : Vector3) (r t : ℝ)
    (hX : HasDerivAt X V t) (hx : X t = r • w)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    HasDerivAt (fun s => unitDirection (X s))
      ((1 / r) • planeProjection w V) t := by
  have hlength : Real.sqrt (X t ⬝ᵥ X t) = r := by
    rw [hx]
    simp [smul_dotProduct, dotProduct_smul, hw]
    rw [← pow_two, Real.sqrt_sq hr.le]
  have hnorm := radius_hasDerivAt X V w r t hX hx hr hw
  apply hasDerivAt_pi.mpr
  intro i
  have h := ((hasDerivAt_pi.mp hX) i).div hnorm (by rw [hlength]; exact hr.ne')
  convert h using 1
  · rfl
  · rw [hlength, hx]
    simp [planeProjection, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp

/-- Newton's monopole acceleration at a specified positive-radius ray. -/
noncomputable def centralAcceleration (mu : ℝ) (x : Vector3) (r : ℝ) : Vector3 :=
  (-mu / r ^ 3) • x

/-- The eccentricity vector in the adopted Newtonian source model. -/
noncomputable def eccentricityVector (mu : ℝ) (x v : Vector3) : Vector3 :=
  (1 / mu) • (v ⨯₃ (x ⨯₃ v)) - unitDirection x

/-- Actual angular-momentum derivative under monopole plus perturbing
acceleration. The monopole exerts no torque. -/
theorem angular_momentum_hasDerivAt (X V : ℝ → Vector3)
    (delta : Vector3) (mu r t : ℝ)
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V (centralAcceleration mu (X t) r + delta) t) :
    HasDerivAt (fun s => X s ⨯₃ V s) (X t ⨯₃ delta) t := by
  have h := cross_product_hasDerivAt X V (V t)
    (centralAcceleration mu (X t) r + delta) t hX hV
  have hc : X t ⨯₃ centralAcceleration mu (X t) r = 0 := by
    simp [centralAcceleration, map_smul]
  simpa only [cross_self, zero_add, map_add, hc] using h

/-- Actual orbital-normal derivative from the force torque, including
removal of the longitudinal component before averaging. -/
theorem angular_normal_hasDerivAt (X V : ℝ → Vector3)
    (n delta : Vector3) (mu r h t : ℝ)
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V (centralAcceleration mu (X t) r + delta) t)
    (hstate : X t ⨯₃ V t = h • n) (hh : 0 < h) (hn : n ⬝ᵥ n = 1) :
    HasDerivAt (fun s => unitDirection (X s ⨯₃ V s))
      ((1 / h) • planeProjection n (X t ⨯₃ delta)) t := by
  exact unit_direction_hasDerivAt (fun s => X s ⨯₃ V s) (X t ⨯₃ delta)
    n h t (angular_momentum_hasDerivAt X V delta mu r t hX hV) hstate hh hn

theorem central_force_cross_momentum (mu r : ℝ) (w v : Vector3)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    centralAcceleration mu (r • w) r ⨯₃ ((r • w) ⨯₃ v) =
      (mu / r) • planeProjection w v := by
  simp only [centralAcceleration, map_smul,
    LinearMap.smul_apply, cross_cross_eq_smul_sub_smul', hw, one_smul]
  ext i
  simp [planeProjection, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- Exact cancellation of the monopole term against the radial-direction
derivative. Only the perturbing acceleration remains in the eccentricity
derivative. -/
theorem eccentricity_force_cancellation (mu r : ℝ) (w v delta : Vector3)
    (hmu : mu ≠ 0) (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    (1 / mu) •
      ((centralAcceleration mu (r • w) r + delta) ⨯₃ ((r • w) ⨯₃ v) +
        v ⨯₃ ((r • w) ⨯₃ (centralAcceleration mu (r • w) r + delta))) -
        (1 / r) • planeProjection w v =
      (1 / mu) • (delta ⨯₃ ((r • w) ⨯₃ v) + v ⨯₃ ((r • w) ⨯₃ delta)) := by
  rw [LinearMap.map_add₂, map_add, central_force_cross_momentum mu r w v hr hw]
  have hcentral : (r • w) ⨯₃ centralAcceleration mu (r • w) r = 0 := by
    simp [centralAcceleration, map_smul]
  rw [hcentral, zero_add]
  ext i
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Eccentricity-vector perturbation law for actual position and velocity
histories under monopole plus arbitrary additional acceleration. -/
theorem eccentricity_vector_hasDerivAt (X V : ℝ → Vector3)
    (w delta : Vector3) (mu r t : ℝ) (hmu : mu ≠ 0) (hr : 0 < r)
    (hw : w ⬝ᵥ w = 1) (hx : X t = r • w)
    (hX : HasDerivAt X (V t) t)
    (hV : HasDerivAt V (centralAcceleration mu (X t) r + delta) t) :
    HasDerivAt (fun s => eccentricityVector mu (X s) (V s))
      ((1 / mu) • (delta ⨯₃ ((X t) ⨯₃ (V t)) +
        V t ⨯₃ ((X t) ⨯₃ delta))) t := by
  have hmomentum := cross_product_hasDerivAt X V (V t)
    (centralAcceleration mu (X t) r + delta) t hX hV
  have hquadratic := cross_product_hasDerivAt V (fun s => X s ⨯₃ V s)
    (centralAcceleration mu (X t) r + delta)
    (V t ⨯₃ V t + X t ⨯₃ (centralAcceleration mu (X t) r + delta)) t hV hmomentum
  have h := (hquadratic.const_smul (1 / mu)).sub
    (unit_direction_hasDerivAt X (V t) w r t hX hx hr hw)
  convert h using 1
  · rfl
  · simp only [cross_self, zero_add]
    rw [hx]
    exact (eccentricity_force_cancellation mu r w (V t) delta hmu hr hw).symm

/-- Intrinsic in-plane rate of a unit eccentricity direction. -/
noncomputable def intrinsicApsidalVelocity (u n d : Vector3) (e : ℝ) : ℝ :=
  n ⬝ᵥ (u ⨯₃ ((1 / e) • planeProjection u d))

theorem intrinsic_apsidal_velocity_eq (u v d : Vector3) (e : ℝ)
    (hu : u ⬝ᵥ u = 1) (huv : u ⬝ᵥ v = 0) :
    intrinsicApsidalVelocity u (u ⨯₃ v) d e = (v ⬝ᵥ d) / e := by
  simp [intrinsicApsidalVelocity, planeProjection, map_smul, map_sub,
    dotProduct_smul, cross_dot_cross, hu, dotProduct_comm v u, huv]
  ring

end Continuance.OrbitalQuadrupole
