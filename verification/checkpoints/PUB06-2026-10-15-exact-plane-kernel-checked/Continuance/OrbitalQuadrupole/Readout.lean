import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# PUB06 Proposition 2.1: normalized orbital channels

This module proves the exact algebra of the manuscript's leading secular
model. Deriving that model from the exterior force and the orbit average
is a separate obligation; the definitions below do not establish it.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

abbrev Vector3 := Fin 3 → ℝ
abbrev Tensor3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The source tensor is symmetric and has zero trace. -/
def IsSTF (Q : Tensor3) : Prop := Q.transpose = Q ∧ Q.trace = 0

/-- The transverse component of a vector relative to a unit normal. -/
def planeProjection (n v : Vector3) : Vector3 := v - (n ⬝ᵥ v) • n

/-- The normalized plane-turn reading. -/
def planeReadout (Q : Tensor3) (n : Vector3) : Vector3 :=
  planeProjection n (Q *ᵥ n)

/-- The normalized intrinsic apsidal reading. -/
def apsidalReadout (Q : Tensor3) (n : Vector3) : ℝ := n ⬝ᵥ (Q *ᵥ n)

/-- Leading secular plane rate, not an assertion about the unaveraged orbit. -/
noncomputable def modelPlaneRate (Q : Tensor3) (n : Vector3) (h C : ℝ) :
    Vector3 := (-(2 * C / h)) • (n ⨯₃ (Q *ᵥ n))

/-- Leading secular intrinsic apsidal rate. -/
noncomputable def modelApsidalRate (Q : Tensor3) (n : Vector3) (h C : ℝ) :
    ℝ := -(3 * C / h) * apsidalReadout Q n

/-- The manuscript's averaged Hamiltonian gradient, in angular-momentum
coordinates. Its analytic derivation remains separate. -/
noncomputable def modelRotationGenerator
    (Q : Tensor3) (n : Vector3) (h C : ℝ) : Vector3 :=
  (C / h) • ((2 : ℝ) • (Q *ᵥ n) - (5 * apsidalReadout Q n) • n)

theorem plane_projection_tangent (n v : Vector3) (hunit : n ⬝ᵥ n = 1) :
    n ⬝ᵥ planeProjection n v = 0 := by
  simp [planeProjection, dotProduct_sub, dotProduct_smul, hunit]

/-- The exact transverse matrix used in the source is I - nnᵀ. -/
theorem plane_projection_matrix (n v : Vector3) :
    ((1 : Tensor3) - vecMulVec n n) *ᵥ v = planeProjection n v := by
  ext i
  simp [planeProjection, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
    mul_comm]

theorem full_readout_reconstruction (Q : Tensor3) (n : Vector3) :
    planeReadout Q n + apsidalReadout Q n • n = Q *ᵥ n := by
  simp [planeReadout, planeProjection, apsidalReadout]

/-- A plane-turn reading vanishes exactly when the normal is an eigenvector.
The longitudinal value supplies the eigenvalue. -/
theorem plane_readout_zero_iff (Q : Tensor3) (n : Vector3) :
    planeReadout Q n = 0 ↔ Q *ᵥ n = apsidalReadout Q n • n := by
  simp [planeReadout, planeProjection, apsidalReadout, sub_eq_zero]

theorem normalize_model_plane_rate (Q : Tensor3) (n : Vector3)
    (h C : ℝ) (hunit : n ⬝ᵥ n = 1) (hh : h ≠ 0) (hC : C ≠ 0) :
    (h / (2 * C)) • (n ⨯₃ modelPlaneRate Q n h C) = planeReadout Q n := by
  rw [modelPlaneRate, map_smul, cross_cross_eq_smul_sub_smul', hunit]
  ext i
  simp [planeReadout, planeProjection, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  ring

theorem normalize_model_apsidal_rate (Q : Tensor3) (n : Vector3)
    (h C : ℝ) (hh : h ≠ 0) (hC : C ≠ 0) :
    (-(h / (3 * C))) * modelApsidalRate Q n h C = apsidalReadout Q n := by
  simp only [modelApsidalRate]
  field_simp

/-- Conditional source statement: supplied rates obeying the secular model
yield both printed normalized channels and the complete vector Qn. -/
theorem normalized_channels_of_model (Q : Tensor3) (n rate : Vector3)
    (apsidalRate h C : ℝ) (hunit : n ⬝ᵥ n = 1) (hh : h ≠ 0) (hC : C ≠ 0)
    (hplane : rate = modelPlaneRate Q n h C)
    (hapsidal : apsidalRate = modelApsidalRate Q n h C) :
    (h / (2 * C)) • (n ⨯₃ rate) = planeReadout Q n ∧
    (-(h / (3 * C))) * apsidalRate = apsidalReadout Q n ∧
    (h / (2 * C)) • (n ⨯₃ rate) +
      ((-(h / (3 * C))) * apsidalRate) • n = Q *ᵥ n := by
  rw [hplane, hapsidal,
    normalize_model_plane_rate Q n h C hunit hh hC,
    normalize_model_apsidal_rate Q n h C hh hC]
  exact ⟨rfl, rfl, full_readout_reconstruction Q n⟩

theorem rotation_generator_plane_rate (Q : Tensor3) (n : Vector3)
    (h C : ℝ) (hh : h ≠ 0) :
    modelRotationGenerator Q n h C ⨯₃ (h • n) = h • modelPlaneRate Q n h C := by
  ext i
  fin_cases i <;>
    simp [modelRotationGenerator, modelPlaneRate, cross_apply,
      Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

theorem rotation_generator_apsidal_rate (Q : Tensor3) (n : Vector3)
    (h C : ℝ) (hunit : n ⬝ᵥ n = 1) :
    n ⬝ᵥ modelRotationGenerator Q n h C = modelApsidalRate Q n h C := by
  simp [modelRotationGenerator, modelApsidalRate, dotProduct_smul,
    dotProduct_sub, apsidalReadout, hunit]
  ring

/-- Specific angular momentum, with the source's units and convention. -/
noncomputable def orbitMomentum (mu a e : ℝ) : ℝ :=
  Real.sqrt (mu * a * (1 - e ^ 2))

/-- The source's positive averaged quadrupole scale. -/
noncomputable def orbitScale (a e : ℝ) : ℝ :=
  3 / (4 * a ^ 3 * (1 - e ^ 2) ^ (3 / 2 : ℝ))

theorem orbit_constants_positive (mu a e : ℝ)
    (hmu : 0 < mu) (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e < 1) :
    0 < orbitMomentum mu a e ∧ 0 < orbitScale a e := by
  have he : 0 < 1 - e ^ 2 := by nlinarith
  constructor
  · exact Real.sqrt_pos.2 (mul_pos (mul_pos hmu ha) he)
  · exact div_pos (by norm_num)
      (mul_pos (mul_pos (by norm_num) (pow_pos ha 3)) (Real.rpow_pos_of_pos he _))

end Continuance.OrbitalQuadrupole
