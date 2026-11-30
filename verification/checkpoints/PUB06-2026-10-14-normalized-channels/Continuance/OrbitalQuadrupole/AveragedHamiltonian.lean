import Continuance.OrbitalQuadrupole.Readout
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# PUB06: differentiating the averaged Hamiltonian

At fixed semimajor axis the averaged energy is proportional to
HᵀQH / |H|⁵. Its directional derivative is derived here. The underlying
Kepler time average and the eccentricity-vector rotation bracket remain
separate obligations.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

/-- A straight variation of the angular-momentum vector H = hn. -/
def momentumPath (n d : Vector3) (h t : ℝ) : Vector3 := h • n + t • d

/-- Averaged quadrupole energy written in angular-momentum coordinates.
The coefficient k is fixed while H varies. -/
noncomputable def momentumEnergy (Q : Tensor3) (H : Vector3) (k : ℝ) : ℝ :=
  k * (H ⬝ᵥ (Q *ᵥ H)) / (Real.sqrt (H ⬝ᵥ H)) ^ 5

theorem momentum_path_length_square (n d : Vector3) (h t : ℝ)
    (hunit : n ⬝ᵥ n = 1) :
    momentumPath n d h t ⬝ᵥ momentumPath n d h t =
      h ^ 2 + 2 * h * t * (n ⬝ᵥ d) + t ^ 2 * (d ⬝ᵥ d) := by
  simp [momentumPath, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, hunit, dotProduct_comm d n]
  ring

theorem momentum_path_quadratic (Q : Tensor3) (n d : Vector3) (h t : ℝ)
    (hsym : Q.transpose = Q) :
    momentumPath n d h t ⬝ᵥ (Q *ᵥ momentumPath n d h t) =
      h ^ 2 * apsidalReadout Q n + 2 * h * t * (d ⬝ᵥ (Q *ᵥ n)) +
        t ^ 2 * (d ⬝ᵥ (Q *ᵥ d)) := by
  have hsymdot : n ⬝ᵥ (Q *ᵥ d) = d ⬝ᵥ (Q *ᵥ n) := by
    simpa [hsym] using dotProduct_transpose_mulVec Q n d
  simp [momentumPath, apsidalReadout, Matrix.mulVec_add, Matrix.mulVec_smul,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hsymdot]
  ring

/-- The analytic derivative gives precisely the printed rotation generator.
No derivative of the Hamiltonian is assumed. -/
theorem momentum_energy_directional_derivative (Q : Tensor3) (n d : Vector3)
    (h C : ℝ) (hh : 0 < h) (hunit : n ⬝ᵥ n = 1) (hsym : Q.transpose = Q) :
    HasDerivAt (fun t => momentumEnergy Q (momentumPath n d h t) (C * h ^ 3))
      (modelRotationGenerator Q n h C ⬝ᵥ d) 0 := by
  have hid := hasDerivAt_id (0 : ℝ)
  have hlength : HasDerivAt
      (fun t => momentumPath n d h t ⬝ᵥ momentumPath n d h t)
      (2 * h * (n ⬝ᵥ d)) 0 := by
    simp_rw [momentum_path_length_square n d h _ hunit]
    convert (((hid.const_mul (2 * h * (n ⬝ᵥ d))).const_add (h ^ 2)).add
      ((hid.pow 2).const_mul (d ⬝ᵥ d))) using 1
    · funext t
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
      ring
    · norm_num
  have hlength0 : momentumPath n d h 0 ⬝ᵥ momentumPath n d h 0 = h ^ 2 := by
    rw [momentum_path_length_square n d h 0 hunit]
    ring
  have hnorm : HasDerivAt
      (fun t => Real.sqrt (momentumPath n d h t ⬝ᵥ momentumPath n d h t))
      (n ⬝ᵥ d) 0 := by
    convert hlength.sqrt (by rw [hlength0]; positivity) using 1
    rw [hlength0, Real.sqrt_sq hh.le]
    field_simp
  have hquad : HasDerivAt
      (fun t => momentumPath n d h t ⬝ᵥ (Q *ᵥ momentumPath n d h t))
      (2 * h * (d ⬝ᵥ (Q *ᵥ n))) 0 := by
    simp_rw [momentum_path_quadratic Q n d h _ hsym]
    convert (((hid.const_mul (2 * h * (d ⬝ᵥ (Q *ᵥ n)))).const_add
      (h ^ 2 * apsidalReadout Q n)).add
      ((hid.pow 2).const_mul (d ⬝ᵥ (Q *ᵥ d)))) using 1
    · funext t
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
      ring
    · norm_num
  have hden := hnorm.pow 5
  have hnz : (Real.sqrt (momentumPath n d h 0 ⬝ᵥ momentumPath n d h 0)) ^ 5 ≠ 0 := by
    rw [hlength0, Real.sqrt_sq hh.le]
    positivity
  have hquot := (hquad.const_mul (C * h ^ 3)).div hden hnz
  convert hquot using 1
  · rfl
  · simp only [Pi.pow_apply]
    rw [hlength0, Real.sqrt_sq hh.le]
    simp [momentumPath, apsidalReadout, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, modelRotationGenerator,
      sub_dotProduct, dotProduct_comm d (Q *ᵥ n)]
    field_simp

end Continuance.OrbitalQuadrupole
