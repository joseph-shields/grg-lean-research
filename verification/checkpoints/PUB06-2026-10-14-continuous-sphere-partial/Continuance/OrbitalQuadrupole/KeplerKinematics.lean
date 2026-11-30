import Continuance.OrbitalQuadrupole.OrbitalKinematics

/-!
# PUB06: Kepler position, velocity and eccentricity record

The explicit conic data have exactly the printed angular momentum and
eccentricity direction. The time-clock construction is separate.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

noncomputable def keplerPosition (u v : Vector3) (a e f : ℝ) : Vector3 :=
  orbitRadius a e f • radialDirection u v f

noncomputable def keplerVelocity (u v : Vector3) (mu a e f : ℝ) : Vector3 :=
  (mu / orbitMomentum mu a e) •
    ((-Real.sin f) • u + (e + Real.cos f) • v)

theorem orbit_momentum_square (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    orbitMomentum mu a e ^ 2 = mu * a * (1 - e ^ 2) := by
  unfold orbitMomentum
  rw [Real.sq_sqrt]
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  positivity

theorem radial_velocity_cross (u v : Vector3) (e f : ℝ) :
    radialDirection u v f ⨯₃ ((-Real.sin f) • u + (e + Real.cos f) • v) =
      (1 + e * Real.cos f) • (u ⨯₃ v) := by
  have hcoef : Real.cos f * (e + Real.cos f) + Real.sin f ^ 2 =
      1 + e * Real.cos f := by nlinarith [Real.sin_sq_add_cos_sq f]
  calc
    _ = (Real.cos f * (e + Real.cos f) + Real.sin f ^ 2) • (u ⨯₃ v) := by
      ext i
      fin_cases i <;>
        simp [radialDirection, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        ring
    _ = _ := by rw [hcoef]

/-- The position and velocity produce the source H=h(u×v), with no
independent angular-momentum hypothesis. -/
theorem kepler_position_cross_velocity (u v : Vector3) (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    keplerPosition u v a e f ⨯₃ keplerVelocity u v mu a e f =
      orbitMomentum mu a e • (u ⨯₃ v) := by
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hcoef : orbitRadius a e f * (mu / orbitMomentum mu a e) *
      (1 + e * Real.cos f) = orbitMomentum mu a e := by
    unfold orbitRadius
    field_simp
    nlinarith [orbit_momentum_square mu a e hmu ha he0 he1]
  rw [keplerPosition, keplerVelocity, LinearMap.map_smul₂, map_smul,
    radial_velocity_cross]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (u ⨯₃ v) i * hcoef

theorem unit_direction_on_ray (w : Vector3) (r : ℝ)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) : unitDirection (r • w) = w := by
  have hlength : (r • w) ⬝ᵥ (r • w) = r ^ 2 := by
    simp [smul_dotProduct, dotProduct_smul, hw]
    ring
  ext i
  rw [unitDirection, hlength, Real.sqrt_sq hr.le]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The actual eccentricity vector of the conic data is e*u. Thus u is
the periapsis direction when e>0. -/
theorem kepler_eccentricity_vector (u v : Vector3) (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    eccentricityVector mu (keplerPosition u v a e f) (keplerVelocity u v mu a e f) =
      e • u := by
  have hmu0 := hmu.ne'
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hun : u ⨯₃ (u ⨯₃ v) = -v := by
    rw [cross_cross_eq_smul_sub_smul', huv, hu]
    simp
  have hvn : v ⨯₃ (u ⨯₃ v) = u := by
    rw [cross_cross_eq_smul_sub_smul', hv]
    simp [huv]
  rw [eccentricityVector, kepler_position_cross_velocity u v mu a e f hmu ha he0 he1]
  rw [keplerPosition, unit_direction_on_ray (radialDirection u v f) (orbitRadius a e f)
    (orbit_radius_positive a e f ha he0 he1) (radial_direction_unit u v f hu hv huv)]
  simp only [keplerVelocity, map_smul, LinearMap.smul_apply,
    LinearMap.map_add₂, hun, hvn]
  ext i
  simp [radialDirection, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem orbit_radius_hasDerivAt (a e f : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    HasDerivAt (orbitRadius a e)
      (a * (1 - e ^ 2) * e * Real.sin f / (1 + e * Real.cos f) ^ 2) f := by
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hden := ((Real.hasDerivAt_cos f).const_mul e).const_add 1
  have h := (hasDerivAt_const f (a * (1 - e ^ 2))).div hden hd.ne'
  convert h using 1
  · rfl
  · simp
    ring

theorem radial_direction_hasDerivAt (u v : Vector3) (f : ℝ) :
    HasDerivAt (radialDirection u v)
      ((-Real.sin f) • u + Real.cos f • v) f := by
  exact ((Real.hasDerivAt_cos f).smul_const u).add ((Real.hasDerivAt_sin f).smul_const v)

/-- Position derivative agrees with the supplied velocity after the
derived areal-law time change. -/
theorem kepler_position_hasDerivAt (u v : Vector3) (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    HasDerivAt (keplerPosition u v a e)
      ((orbitRadius a e f ^ 2 / orbitMomentum mu a e) • keplerVelocity u v mu a e f) f := by
  have hr := orbit_radius_hasDerivAt a e f he0 he1
  have hw := radial_direction_hasDerivAt u v f
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hm := orbit_momentum_square mu a e hmu ha he0 he1
  convert hr.smul hw using 1
  · rfl
  · ext i
    simp [keplerVelocity, orbitRadius, radialDirection, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination
      (Real.sin f * u i - (e + Real.cos f) * v i) * hm -
        (orbitMomentum mu a e ^ 2 * e * v i) * (Real.sin_sq_add_cos_sq f)

/-- Velocity satisfies the monopole Newton acceleration after the same
time change, so the constructed clock parameterizes an actual Kepler conic. -/
theorem kepler_velocity_hasDerivAt (u v : Vector3) (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    HasDerivAt (keplerVelocity u v mu a e)
      ((orbitRadius a e f ^ 2 / orbitMomentum mu a e) •
        centralAcceleration mu (keplerPosition u v a e f) (orbitRadius a e f)) f := by
  have h := (((Real.hasDerivAt_sin f).neg.smul_const u).add
    (((Real.hasDerivAt_cos f).const_add e).smul_const v)).const_smul (mu / orbitMomentum mu a e)
  have hr := (orbit_radius_positive a e f ha he0 he1).ne'
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  convert h using 1
  · rfl
  · ext i
    simp [centralAcceleration, keplerPosition, radialDirection,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

end Continuance.OrbitalQuadrupole
