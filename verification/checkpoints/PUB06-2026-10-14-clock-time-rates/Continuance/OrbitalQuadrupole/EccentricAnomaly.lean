import Continuance.OrbitalQuadrupole.KeplerKinematics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# PUB06: the interior true-to-eccentric anomaly map

A cotangent/arctangent representation is smooth across apocentre.
The periapsis endpoints require limits and are handled separately.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix Filter Set
open scoped Topology

noncomputable def eccentricStretch (e : ℝ) : ℝ :=
  Real.sqrt ((1 + e) / (1 - e))

noncomputable def eccentricAnomalyInterior (e f : ℝ) : ℝ :=
  Real.pi - 2 * Real.arctan (eccentricStretch e * Real.cos (f / 2) / Real.sin (f / 2))

theorem eccentric_stretch_positive (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < eccentricStretch e := by
  apply Real.sqrt_pos.2
  exact div_pos (by linarith) (by linarith)

theorem eccentric_stretch_square (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    eccentricStretch e ^ 2 = (1 + e) / (1 - e) := by
  unfold eccentricStretch
  rw [Real.sq_sqrt]
  exact (div_pos (by linarith) (by linarith)).le

theorem eccentric_stretch_product (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    eccentricStretch e * (1 - e) = Real.sqrt (1 - e ^ 2) := by
  have hp : 0 < 1 - e := by linarith
  have hn : 0 ≤ (1 + e) / (1 - e) := (div_pos (by linarith) hp).le
  calc
    _ = Real.sqrt ((1 + e) / (1 - e)) * Real.sqrt ((1 - e) ^ 2) := by
      rw [Real.sqrt_sq hp.le]
      rfl
    _ = Real.sqrt (((1 + e) / (1 - e)) * (1 - e) ^ 2) := (Real.sqrt_mul hn _).symm
    _ = _ := by congr 1; field_simp; ring

theorem half_angle_cosine (f : ℝ) :
    Real.cos f = 2 * Real.cos (f / 2) ^ 2 - 1 := by
  convert Real.cos_two_mul (f / 2) using 1
  congr 1
  ring

theorem eccentric_half_angle_denominator (e f : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) :
    (1 - e) * (Real.sin (f / 2) ^ 2 +
      eccentricStretch e ^ 2 * Real.cos (f / 2) ^ 2) = 1 + e * Real.cos f := by
  have hs : Real.sin (f / 2) ^ 2 = 1 - Real.cos (f / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (f / 2)]
  have hp : 0 < 1 - e := by linarith
  rw [eccentric_stretch_square e he0 he1, hs, half_angle_cosine f]
  field_simp
  ring

theorem cos_pi_sub_two_arctan (y : ℝ) :
    Real.cos (Real.pi - 2 * Real.arctan y) = (y ^ 2 - 1) / (1 + y ^ 2) := by
  have hp : 0 < 1 + y ^ 2 := by positivity
  rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

theorem eccentric_anomaly_interior_cos (e f : ℝ) (he0 : 0 ≤ e) (he1 : e < 1)
    (hf0 : 0 < f) (hf1 : f < 2 * Real.pi) :
    Real.cos (eccentricAnomalyInterior e f) =
      (e + Real.cos f) / (1 + e * Real.cos f) := by
  have hspos : 0 < Real.sin (f / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hp : 0 < 1 - e := by linarith
  have hs : Real.sin (f / 2) ^ 2 = 1 - Real.cos (f / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (f / 2)]
  unfold eccentricAnomalyInterior
  rw [cos_pi_sub_two_arctan]
  apply (div_eq_div_iff (by positivity) hd.ne').2
  simp only [div_pow, mul_pow]
  rw [eccentric_stretch_square e he0 he1]
  field_simp
  rw [hs, half_angle_cosine f]
  ring

theorem eccentric_anomaly_interior_hasDerivAt (e f : ℝ)
    (he0 : 0 ≤ e) (he1 : e < 1) (hf0 : 0 < f) (hf1 : f < 2 * Real.pi) :
    HasDerivAt (eccentricAnomalyInterior e)
      (Real.sqrt (1 - e ^ 2) / (1 + e * Real.cos f)) f := by
  have hspos : 0 < Real.sin (f / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hp : 0 < 1 - e := by linarith
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hhalf := (hasDerivAt_id f).div_const 2
  have hy := (hhalf.cos.div hhalf.sin hspos.ne').const_mul (eccentricStretch e)
  have hE := (hasDerivAt_const f Real.pi).sub (hy.arctan.const_mul 2)
  have hden := eccentric_half_angle_denominator e f he0 he1
  have hproduct := eccentric_stretch_product e he0 he1
  have hDpos : 0 < Real.sin (f / 2) ^ 2 +
      eccentricStretch e ^ 2 * Real.cos (f / 2) ^ 2 := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hspos)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  convert hE using 1
  · funext x
    simp [eccentricAnomalyInterior]
    ring
  · dsimp only [Pi.div_apply, id_eq]
    calc
      _ = eccentricStretch e / (Real.sin (f / 2) ^ 2 +
          eccentricStretch e ^ 2 * Real.cos (f / 2) ^ 2) := by
        rw [← hproduct, ← hden]
        field_simp
      _ = _ := by
        field_simp
        linear_combination (-eccentricStretch e) * (Real.sin_sq_add_cos_sq (f / 2))

/-- Eccentric-anomaly clock before endpoint extension. -/
noncomputable def keplerClockInterior (mu a e f : ℝ) : ℝ :=
  Real.sqrt (a ^ 3 / mu) *
    (eccentricAnomalyInterior e f - e * Real.sin (eccentricAnomalyInterior e f))

/-- Interior time derivative derived from the anomaly map, not assumed. -/
theorem kepler_clock_interior_hasDerivAt (mu a e f : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1)
    (hf0 : 0 < f) (hf1 : f < 2 * Real.pi) :
    HasDerivAt (keplerClockInterior mu a e)
      (orbitRadius a e f ^ 2 / orbitMomentum mu a e) f := by
  have hE := eccentric_anomaly_interior_hasDerivAt e f he0 he1 hf0 hf1
  have h := (hE.sub (hE.sin.const_mul e)).const_mul (Real.sqrt (a ^ 3 / mu))
  have hx : 0 < 1 - e ^ 2 := by nlinarith
  have hh := (orbit_constants_positive mu a e hmu ha he0 he1).1.ne'
  have hd : 0 < 1 + e * Real.cos f := by nlinarith [Real.neg_one_le_cos f]
  have hc : Real.sqrt (a ^ 3 / mu) * orbitMomentum mu a e =
      a ^ 2 * Real.sqrt (1 - e ^ 2) := by
    have hprod := orbit_period_momentum_product mu a e hmu ha he0 he1
    unfold orbitPeriod at hprod
    nlinarith [Real.pi_pos]
  convert h using 1
  · rfl
  · rw [eccentric_anomaly_interior_cos e f he0 he1 hf0 hf1]
    unfold orbitRadius
    field_simp
    linear_combination -(1 - e ^ 2) * Real.sqrt (1 - e ^ 2) * hc -
      a ^ 2 * (1 - e ^ 2) * (Real.sq_sqrt hx.le)

end Continuance.OrbitalQuadrupole
