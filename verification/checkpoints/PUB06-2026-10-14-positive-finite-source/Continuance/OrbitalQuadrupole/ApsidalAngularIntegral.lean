import Continuance.OrbitalQuadrupole.OrbitAverage

/-!
# PUB06: exact apsidal angular polynomial integral

This module proves the angular algebra and integral. ApsidalForce.lean
separately proves the binding to the literal eccentricity-force integrand.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

/-- Polynomial numerator from the projected eccentricity-force expression.
Its binding is proved separately in ApsidalForce.lean. -/
noncomputable def apsidalAngularPolynomial (U V W e c s : ℝ) : ℝ :=
  (1 + e * c) ^ 2 *
    (-3 * (U * c + W * s) + 15 / 2 * c * (U * c ^ 2 + 2 * W * c * s + V * s ^ 2)) +
  3 * s * (1 + e * c) * (c * (W * c + V * s) - s * (U * c + W * s))

noncomputable def apsidalCosCoefficients (U V e : ℝ) : Fin 6 → ℝ :=
  ![0, -6 * U + 21 / 2 * V, e * (-9 * U + 18 * V),
    21 / 2 * (U - V) + e ^ 2 * (-3 * U + 15 / 2 * V),
    18 * e * (U - V), 15 / 2 * e ^ 2 * (U - V)]

def apsidalSinCosCoefficients (W e : ℝ) : Fin 5 → ℝ :=
  ![-6 * W, -9 * e * W, (21 - 3 * e ^ 2) * W,
    36 * e * W, 15 * e ^ 2 * W]

/-- The numerator reduces to cosine powers and sine times cosine powers,
using only the unit-circle identity. -/
theorem apsidal_angular_polynomial_normal_form (U V W e c s : ℝ)
    (hcircle : s ^ 2 + c ^ 2 = 1) :
    apsidalAngularPolynomial U V W e c s =
      (∑ k : Fin 6, apsidalCosCoefficients U V e k * c ^ (k : ℕ)) +
        ∑ k : Fin 5, apsidalSinCosCoefficients W e k * (s * c ^ (k : ℕ)) := by
  simp [apsidalAngularPolynomial, apsidalCosCoefficients, apsidalSinCosCoefficients,
    Fin.sum_univ_succ]
  linear_combination (-(3 : ℝ) / 2) * (c * e + 1) *
    (2 * U * c - 5 * V * c ^ 2 * e - 7 * V * c + 2 * W * s) * hcircle

theorem full_turn_cos_odd_integral (n : ℕ) :
    (∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ (2 * n + 1)) = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd (a := (0 : ℝ)) (b := 2 * Real.pi) 0 n
  simpa [Real.sin_two_mul] using h

theorem full_turn_sin_cos_integral (n : ℕ) :
    (∫ f in (0 : ℝ)..(2 * Real.pi), Real.sin f * Real.cos f ^ n) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0 n
  norm_num [Real.cos_two_mul] at h
  exact h

theorem full_turn_cos_square_integral :
    (∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp [Real.sin_two_mul]

theorem full_turn_cos_fourth_integral :
    (∫ f in (0 : ℝ)..(2 * Real.pi), Real.cos f ^ 4) = 3 * Real.pi / 4 := by
  have h := integral_cos_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (n := 2)
  rw [full_turn_cos_square_integral] at h
  norm_num [Real.sin_two_mul] at h
  convert h using 1
  ring

/-- The exact full-turn numerator is (9πe/2)(U+V). Cross-frame mixed
coefficients and all higher odd moments cancel. -/
theorem apsidal_angular_polynomial_integral (U V W e : ℝ) :
    (∫ f in (0 : ℝ)..(2 * Real.pi),
      apsidalAngularPolynomial U V W e (Real.cos f) (Real.sin f)) =
      9 * Real.pi * e / 2 * (U + V) := by
  have hc (k : Fin 6) : IntervalIntegrable
      (fun f => apsidalCosCoefficients U V e k * Real.cos f ^ (k : ℕ))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs (k : Fin 5) : IntervalIntegrable
      (fun f => apsidalSinCosCoefficients W e k * (Real.sin f * Real.cos f ^ (k : ℕ)))
      volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp_rw [apsidal_angular_polynomial_normal_form U V W e _ _ (Real.sin_sq_add_cos_sq _)]
  have hcSum : IntervalIntegrable (fun f =>
      ∑ k : Fin 6, apsidalCosCoefficients U V e k * Real.cos f ^ (k : ℕ))
      volume 0 (2 * Real.pi) := IntervalIntegrable.sum Finset.univ (fun k _ => hc k)
  have hsSum : IntervalIntegrable (fun f =>
      ∑ k : Fin 5, apsidalSinCosCoefficients W e k * (Real.sin f * Real.cos f ^ (k : ℕ)))
      volume 0 (2 * Real.pi) := IntervalIntegrable.sum Finset.univ (fun k _ => hs k)
  rw [intervalIntegral.integral_add hcSum hsSum,
    intervalIntegral.integral_finsetSum (fun k _ => hc k),
    intervalIntegral.integral_finsetSum (fun k _ => hs k)]
  simp_rw [intervalIntegral.integral_const_mul, full_turn_sin_cos_integral]
  simp only [Fin.sum_univ_succ, apsidalCosCoefficients, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num [full_turn_cos_square_integral, full_turn_cos_fourth_integral,
    full_turn_cos_odd_integral 0, full_turn_cos_odd_integral 1,
    full_turn_cos_odd_integral 2]
  ring

end Continuance.OrbitalQuadrupole
