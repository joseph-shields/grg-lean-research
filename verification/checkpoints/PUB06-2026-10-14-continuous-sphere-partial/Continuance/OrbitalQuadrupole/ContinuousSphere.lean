import Continuance.OrbitalQuadrupole.PositiveSource
import Continuance.OrbitalQuadrupole.ApsidalAngularIntegral

/-!
# PUB06: spherical-coordinate surface integral

This module defines solid angle by its explicit polar-coordinate Jacobian
and reduces all coordinate monomials to two one-dimensional exact integrals.
The second and fourth moments, and the manuscript density, follow from
these reductions once their scalar integrals are evaluated.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix MeasureTheory

noncomputable def sphericalPoint (theta phi : ℝ) : Vector3 :=
  ![Real.sin theta * Real.cos phi,
    Real.sin theta * Real.sin phi,
    Real.cos theta]

noncomputable def solidAngleIntegral (F : Vector3 → ℝ) : ℝ :=
  ∫ theta in (0 : ℝ)..Real.pi,
    ∫ phi in (0 : ℝ)..(2 * Real.pi),
      Real.sin theta * F (sphericalPoint theta phi)

theorem spherical_point_unit (theta phi : ℝ) :
    sphericalPoint theta phi ⬝ᵥ sphericalPoint theta phi = 1 := by
  simp [sphericalPoint, dotProduct, Fin.sum_univ_three]
  have hphi := Real.sin_sq_add_cos_sq phi
  have htheta := Real.sin_sq_add_cos_sq theta
  nlinarith [sq_nonneg (Real.sin theta)]

theorem solid_angle_separated (A B : ℝ → ℝ) :
    (∫ theta in (0 : ℝ)..Real.pi,
      ∫ phi in (0 : ℝ)..(2 * Real.pi), A theta * B phi) =
      (∫ theta in (0 : ℝ)..Real.pi, A theta) *
        (∫ phi in (0 : ℝ)..(2 * Real.pi), B phi) := by
  calc
    _ = ∫ theta in (0 : ℝ)..Real.pi,
          A theta * (∫ phi in (0 : ℝ)..(2 * Real.pi), B phi) := by
      apply intervalIntegral.integral_congr
      intro theta _
      exact intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [intervalIntegral.integral_mul_const]

noncomputable def solidAngleMonomial (p q r : ℕ) : ℝ :=
  solidAngleIntegral (fun n => n 0 ^ p * n 1 ^ q * n 2 ^ r)

/-- Exact separation of an arbitrary coordinate monomial on the sphere. -/
theorem solid_angle_monomial_factor (p q r : ℕ) :
    solidAngleMonomial p q r =
      (∫ theta in (0 : ℝ)..Real.pi,
        Real.sin theta ^ (p + q + 1) * Real.cos theta ^ r) *
        (∫ phi in (0 : ℝ)..(2 * Real.pi),
          Real.cos phi ^ p * Real.sin phi ^ q) := by
  have hpoint (theta phi : ℝ) :
      Real.sin theta *
          ((Real.sin theta * Real.cos phi) ^ p *
            (Real.sin theta * Real.sin phi) ^ q * Real.cos theta ^ r) =
        (Real.sin theta ^ (p + q + 1) * Real.cos theta ^ r) *
          (Real.cos phi ^ p * Real.sin phi ^ q) := by
    simp only [mul_pow, pow_add, pow_one]
    ring
  unfold solidAngleMonomial solidAngleIntegral
  change (∫ theta in (0 : ℝ)..Real.pi,
    ∫ phi in (0 : ℝ)..(2 * Real.pi),
      Real.sin theta *
        ((Real.sin theta * Real.cos phi) ^ p *
          (Real.sin theta * Real.sin phi) ^ q * Real.cos theta ^ r)) = _
  simp_rw [hpoint]
  exact solid_angle_separated _ _

theorem full_turn_phi_cos_odd (n q : ℕ) :
    (∫ phi in (0 : ℝ)..(2 * Real.pi),
      Real.cos phi ^ (2 * n + 1) * Real.sin phi ^ q) = 0 := by
  have h := integral_sin_pow_mul_cos_pow_odd
    (a := (0 : ℝ)) (b := 2 * Real.pi) q n
  rw [Real.sin_two_pi] at h
  simpa [mul_comm] using h

theorem full_turn_phi_sin_odd (p n : ℕ) :
    (∫ phi in (0 : ℝ)..(2 * Real.pi),
      Real.cos phi ^ p * Real.sin phi ^ (2 * n + 1)) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow
    (a := (0 : ℝ)) (b := 2 * Real.pi) n p
  rw [Real.cos_two_pi] at h
  simpa [mul_comm] using h

theorem polar_sin_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta) = 2 := by
  norm_num

theorem polar_sin_cube_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta ^ 3) = 4 / 3 := by
  norm_num [integral_sin_pow_odd]

theorem polar_sin_fifth_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta ^ 5) = 16 / 15 := by
  have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) (n := 3)
  rw [polar_sin_cube_integral] at h
  norm_num at h
  convert h using 1

theorem polar_sin_cos_square_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta * Real.cos theta ^ 2) = 2 / 3 := by
  norm_num [integral_sin_mul_cos_sq, Real.cos_pi]

theorem polar_sin_cube_cos_square_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta ^ 3 * Real.cos theta ^ 2) =
      4 / 15 := by
  rw [integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 1 2]
  norm_num [Real.cos_pi]
  calc
    (∫ u in (-1 : ℝ)..1, u ^ 2 * (1 - u ^ 2)) =
        (∫ u in (-1 : ℝ)..1, u ^ 2 - u ^ 4) := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = (∫ u in (-1 : ℝ)..1, u ^ 2) - (∫ u in (-1 : ℝ)..1, u ^ 4) := by
      rw [intervalIntegral.integral_sub]
      · exact (continuous_id.pow 2).intervalIntegrable _ _
      · exact (continuous_id.pow 4).intervalIntegrable _ _
    _ = 4 / 15 := by rw [integral_pow, integral_pow]; norm_num

theorem polar_sin_cos_fourth_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta * Real.cos theta ^ 4) = 2 / 5 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 0 4
  norm_num [Real.cos_pi, integral_pow] at h
  exact h

theorem polar_sin_cos_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta * Real.cos theta) = 0 := by
  simp [integral_sin_mul_cos₁]

theorem polar_sin_cos_cube_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta * Real.cos theta ^ 3) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 0 3
  norm_num [Real.cos_pi, integral_pow] at h
  exact h

theorem polar_sin_cube_cos_integral :
    (∫ theta in (0 : ℝ)..Real.pi, Real.sin theta ^ 3 * Real.cos theta) = 0 := by
  have h := integral_sin_pow_odd_mul_cos_pow (a := (0 : ℝ)) (b := Real.pi) 1 1
  norm_num [Real.cos_pi] at h
  rw [h]
  calc
    (∫ u in (-1 : ℝ)..1, u * (1 - u ^ 2)) =
        ∫ u in (-1 : ℝ)..1, u - u ^ 3 := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_sub]
      · norm_num [integral_pow]
      · exact continuous_id.intervalIntegrable _ _
      · exact (continuous_id.pow 3).intervalIntegrable _ _

theorem full_turn_sin_square_integral :
    (∫ phi in (0 : ℝ)..(2 * Real.pi), Real.sin phi ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp [Real.sin_two_pi]

theorem full_turn_sin_fourth_integral :
    (∫ phi in (0 : ℝ)..(2 * Real.pi), Real.sin phi ^ 4) =
      3 * Real.pi / 4 := by
  have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (n := 2)
  rw [full_turn_sin_square_integral] at h
  norm_num [Real.sin_two_pi] at h
  convert h using 1
  ring

theorem full_turn_sin_square_cos_square_integral :
    (∫ phi in (0 : ℝ)..(2 * Real.pi),
      Real.cos phi ^ 2 * Real.sin phi ^ 2) = Real.pi / 4 := by
  calc
    _ = ∫ phi in (0 : ℝ)..(2 * Real.pi),
          Real.sin phi ^ 2 * Real.cos phi ^ 2 := by
      apply intervalIntegral.integral_congr
      intro phi _
      ring
    _ = Real.pi / 4 := by
      rw [integral_sin_sq_mul_cos_sq]
      have h8 : Real.sin (Real.pi * 8) = 0 := by
        simpa [mul_comm] using Real.sin_nat_mul_pi 8
      rw [show 4 * (2 * Real.pi) = Real.pi * 8 by ring, h8]
      norm_num
      ring

theorem solid_angle_monomial_zero : solidAngleMonomial 0 0 0 = 4 * Real.pi := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_integral]
  ring

theorem solid_angle_monomial_x_square :
    solidAngleMonomial 2 0 0 = 4 * Real.pi / 3 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_integral, full_turn_cos_square_integral]
  ring

theorem solid_angle_monomial_y_square :
    solidAngleMonomial 0 2 0 = 4 * Real.pi / 3 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_integral, full_turn_sin_square_integral]
  ring

theorem solid_angle_monomial_z_square :
    solidAngleMonomial 0 0 2 = 4 * Real.pi / 3 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cos_square_integral, polar_sin_integral]
  ring

theorem solid_angle_monomial_x_fourth :
    solidAngleMonomial 4 0 0 = 4 * Real.pi / 5 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_fifth_integral, full_turn_cos_fourth_integral]
  ring

theorem solid_angle_monomial_y_fourth :
    solidAngleMonomial 0 4 0 = 4 * Real.pi / 5 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_fifth_integral, full_turn_sin_fourth_integral]
  ring

theorem solid_angle_monomial_z_fourth :
    solidAngleMonomial 0 0 4 = 4 * Real.pi / 5 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cos_fourth_integral, polar_sin_integral]
  ring

theorem solid_angle_monomial_xy_square :
    solidAngleMonomial 2 2 0 = 4 * Real.pi / 15 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_fifth_integral, full_turn_sin_square_cos_square_integral]
  ring

theorem solid_angle_monomial_xz_square :
    solidAngleMonomial 2 0 2 = 4 * Real.pi / 15 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_cos_square_integral, full_turn_cos_square_integral]
  ring

theorem solid_angle_monomial_yz_square :
    solidAngleMonomial 0 2 2 = 4 * Real.pi / 15 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_cos_square_integral, full_turn_sin_square_integral]
  ring

theorem solid_angle_monomial_x_odd (n q r : ℕ) :
    solidAngleMonomial (2 * n + 1) q r = 0 := by
  rw [solid_angle_monomial_factor, full_turn_phi_cos_odd]
  ring

theorem solid_angle_monomial_y_odd (p n r : ℕ) :
    solidAngleMonomial p (2 * n + 1) r = 0 := by
  rw [solid_angle_monomial_factor, full_turn_phi_sin_odd]
  ring

theorem solid_angle_monomial_z_one : solidAngleMonomial 0 0 1 = 0 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cos_integral]

theorem solid_angle_monomial_z_cube : solidAngleMonomial 0 0 3 = 0 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cos_cube_integral]

theorem solid_angle_monomial_x_square_z : solidAngleMonomial 2 0 1 = 0 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_cos_integral]

theorem solid_angle_monomial_y_square_z : solidAngleMonomial 0 2 1 = 0 := by
  rw [solid_angle_monomial_factor]
  norm_num [polar_sin_cube_cos_integral]

/-- The coordinate definition of solid angle has total area 4π. -/
theorem solid_angle_total : solidAngleIntegral (fun _ => 1) = 4 * Real.pi := by
  simpa [solidAngleMonomial] using solid_angle_monomial_zero

/-- The continuous coordinate surface integral has zero dipole. -/
theorem solid_angle_dipole (i : Fin 3) :
    solidAngleIntegral (fun n => n i) = 0 := by
  fin_cases i
  · simpa [solidAngleMonomial] using solid_angle_monomial_x_odd 0 0 0
  · simpa [solidAngleMonomial] using solid_angle_monomial_y_odd 0 0 0
  · simpa [solidAngleMonomial] using solid_angle_monomial_z_one

theorem solid_angle_product_comm (i j : Fin 3) :
    solidAngleIntegral (fun n => n i * n j) =
      solidAngleIntegral (fun n => n j * n i) := by
  congr 1
  funext n
  ring

/-- The exact second moment of the coordinate solid-angle integral. -/
theorem solid_angle_second_moment (i j : Fin 3) :
    solidAngleIntegral (fun n => n i * n j) =
      if i = j then 4 * Real.pi / 3 else 0 := by
  fin_cases i <;> fin_cases j
  · simpa [solidAngleMonomial, pow_two] using solid_angle_monomial_x_square
  · simpa [solidAngleMonomial] using solid_angle_monomial_x_odd 0 1 0
  · simpa [solidAngleMonomial] using solid_angle_monomial_x_odd 0 0 1
  · exact (solid_angle_product_comm 1 0).trans (by
      simpa [solidAngleMonomial] using solid_angle_monomial_x_odd 0 1 0)
  · simpa [solidAngleMonomial, pow_two] using solid_angle_monomial_y_square
  · simpa [solidAngleMonomial] using solid_angle_monomial_y_odd 0 0 1
  · exact (solid_angle_product_comm 2 0).trans (by
      simpa [solidAngleMonomial] using solid_angle_monomial_x_odd 0 0 1)
  · exact (solid_angle_product_comm 2 1).trans (by
      simpa [solidAngleMonomial] using solid_angle_monomial_y_odd 0 0 1)
  · simpa [solidAngleMonomial, pow_two] using solid_angle_monomial_z_square

set_option maxHeartbeats 1000000 in
theorem solid_angle_third_moment (i j k : Fin 3) :
    solidAngleIntegral (fun n => n i * n j * n k) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    solve
    | (convert solid_angle_monomial_x_odd 1 0 0 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_y_odd 0 1 0 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_z_cube using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_x_odd 0 2 0 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_x_odd 0 1 1 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_x_odd 0 0 2 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_y_odd 2 0 0 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_y_odd 0 0 2 using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_x_square_z using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))
    | (convert solid_angle_monomial_y_square_z using 1 <;>
        simp [solidAngleMonomial] <;> (congr 1; funext n; ring))

set_option maxHeartbeats 2000000 in
/-- The exact isotropic fourth moment, including every mixed component. -/
theorem solid_angle_fourth_moment (i j k l : Fin 3) :
    solidAngleIntegral (fun n => n i * n j * n k * n l) =
      4 * Real.pi / 15 *
        ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
          (if i = k then 1 else 0) * (if j = l then 1 else 0) +
          (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num <;>
    solve
    | (convert solid_angle_monomial_x_fourth using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_y_fourth using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_z_fourth using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_xy_square using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_xz_square using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_yz_square using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 1 1 0 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 1 0 1 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 0 3 0 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_y_odd 0 1 1 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 0 0 3 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_y_odd 0 0 3 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_y_odd 2 0 1 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 0 2 1 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))
    | (convert solid_angle_monomial_x_odd 0 1 2 using 1 <;>
        ring_nf <;> simp [solidAngleMonomial] <;>
          (solve | (congr 1; funext n; ring) | ring))

/-- The paper's mass per solid angle, with the same 4π normalization. -/
noncomputable def continuousSourceDensity (A : Tensor3) (M epsilon : ℝ)
    (n : Vector3) : ℝ :=
  M / (4 * Real.pi) * (1 + epsilon * (n ⬝ᵥ (A *ᵥ n)))

theorem continuous_source_density_positive (A : Tensor3) (M epsilon : ℝ)
    (hM : 0 < M) (n : Vector3)
    (hsmall : |epsilon * (n ⬝ᵥ (A *ᵥ n))| < 1) :
    0 < continuousSourceDensity A M epsilon n := by
  have hfactor : 0 < 1 + epsilon * (n ⬝ᵥ (A *ᵥ n)) := by
    rcases abs_lt.mp hsmall with ⟨hlo, _⟩
    linarith
  exact mul_pos (div_pos hM (mul_pos (by norm_num) Real.pi_pos)) hfactor

/-- Literal continuous-density moment from the manuscript, using the
explicit polar-coordinate solid-angle integral defined above. -/
noncomputable def continuousSourceMoment (A : Tensor3) (G M R epsilon : ℝ) : Tensor3 :=
  fun i j => G * R ^ 2 *
    solidAngleIntegral (fun n => continuousSourceDensity A M epsilon n *
      (n i * n j - if i = j then (1 / 3 : ℝ) else 0))

end Continuance.OrbitalQuadrupole
