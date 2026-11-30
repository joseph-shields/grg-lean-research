import Continuance.OrbitalQuadrupole.KeplerAverage

/-!
# PUB06: exterior quadrupole potential and force

The force is proved to be the negative directional gradient of the
printed quadrupole potential at every positive-radius unit ray.
This concerns the quadrupole perturbation; the monopole term is separate.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

/-- The quadrupole part -3 xᵀQx/(2|x|⁵) of the source exterior potential. -/
noncomputable def quadrupolePotential (Q : Tensor3) (x : Vector3) : ℝ :=
  momentumEnergy Q x (-(3 : ℝ) / 2)

/-- The candidate acceleration from that potential, using the actual
Euclidean radius of x. -/
noncomputable def quadrupoleForce (Q : Tensor3) (x : Vector3) : Vector3 :=
  let r := Real.sqrt (x ⬝ᵥ x)
  (3 / r ^ 5) • (Q *ᵥ x) - (15 / (2 * r ^ 7) * (x ⬝ᵥ (Q *ᵥ x))) • x

theorem quadrupole_potential_on_ray (Q : Tensor3) (w : Vector3) (r : ℝ)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    quadrupolePotential Q (r • w) =
      -(3 : ℝ) / (2 * r ^ 3) * apsidalReadout Q w := by
  have hlength : (r • w) ⬝ᵥ (r • w) = r ^ 2 := by
    simp [smul_dotProduct, dotProduct_smul, hw]
    ring
  unfold quadrupolePotential momentumEnergy
  rw [hlength, Real.sqrt_sq hr.le]
  simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, apsidalReadout]
  field_simp

theorem quadrupole_force_on_ray (Q : Tensor3) (w : Vector3) (r : ℝ)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    quadrupoleForce Q (r • w) =
      (3 / r ^ 4) • (Q *ᵥ w) -
        (15 / (2 * r ^ 4) * apsidalReadout Q w) • w := by
  have hlength : (r • w) ⬝ᵥ (r • w) = r ^ 2 := by
    simp [smul_dotProduct, dotProduct_smul, hw]
    ring
  unfold quadrupoleForce
  rw [hlength, Real.sqrt_sq hr.le]
  ext i
  simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    apsidalReadout, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The force is the negative gradient, proved via the previously checked
analytic derivative and the exact coefficient conversion. -/
theorem quadrupole_potential_directional_derivative (Q : Tensor3)
    (w d : Vector3) (r : ℝ) (hr : 0 < r)
    (hw : w ⬝ᵥ w = 1) (hsym : Q.transpose = Q) :
    HasDerivAt (fun t : ℝ => quadrupolePotential Q (r • w + t • d))
      (-(quadrupoleForce Q (r • w) ⬝ᵥ d)) 0 := by
  have hk : (-(3 : ℝ) / (2 * r ^ 3)) * r ^ 3 = -(3 : ℝ) / 2 := by
    field_simp
  have hgen : modelRotationGenerator Q w r (-(3 : ℝ) / (2 * r ^ 3)) =
      -quadrupoleForce Q (r • w) := by
    rw [quadrupole_force_on_ray Q w r hr hw]
    ext i
    simp [modelRotationGenerator, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hderiv := momentum_energy_directional_derivative Q w d r
    (-(3 : ℝ) / (2 * r ^ 3)) hr hw hsym
  rw [hk, hgen, neg_dotProduct] at hderiv
  exact hderiv

/-- The radial force part exerts no torque. The remaining torque is
3/r³ times the oriented quadratic response. -/
theorem quadrupole_torque_on_ray (Q : Tensor3) (w : Vector3) (r : ℝ)
    (hr : 0 < r) (hw : w ⬝ᵥ w = 1) :
    (r • w) ⨯₃ quadrupoleForce Q (r • w) =
      (3 / r ^ 3) • (w ⨯₃ (Q *ᵥ w)) := by
  rw [quadrupole_force_on_ray Q w r hr hw]
  ext i
  fin_cases i <;>
    simp [cross_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

end Continuance.OrbitalQuadrupole
