import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneSymmetry

/-!
# PUB06 Corollary 5.2: a stronger three-retained triple

For printed axes 1, 3 and 5, five positive rank-one terms certify the
manuscript's universal worst-triple lower bound. This triple does not attain
that bound; its exact characteristic polynomial is recorded separately.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private noncomputable def icoThreeStrongRowOne : Fin 5 → ℝ :=
  ![1,1/2,Real.sqrt 5/10,-Real.sqrt 5/5,Real.sqrt 5/10]
private noncomputable def icoThreeStrongRowTwo : Fin 5 → ℝ :=
  ![0,1,-Real.sqrt 5/5,0,Real.sqrt 5/5]
private noncomputable def icoThreeStrongRowThree : Fin 5 → ℝ :=
  ![0,0,1,3/4,3/4]
private noncomputable def icoThreeStrongRowFour : Fin 5 → ℝ :=
  ![0,0,0,1,3/7]
private noncomputable def icoThreeStrongRowFive : Fin 5 → ℝ :=
  ![0,0,0,0,1]

private theorem ico_sqrt_five_cubed_strong :
    (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]

private theorem ico_large_small_product_strong :
    icoLarge * icoSmall = Real.sqrt 5 / 5 := by
  rw [mul_comm, ico_small_large_product]

/-- Exact five-square certificate for retained printed axes 1, 3 and 5. -/
theorem ico_three_strong_defect_outer :
    icoThreeRetainedDefect 0 2 4 =
      (2*Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeStrongRowOne icoThreeStrongRowOne +
      (3*Real.sqrt 5/10:ℝ) •
        vecMulVec icoThreeStrongRowTwo icoThreeStrongRowTwo +
      (8*Real.sqrt 5/25:ℝ) •
        vecMulVec icoThreeStrongRowThree icoThreeStrongRowThree +
      (7*Real.sqrt 5/50:ℝ) •
        vecMulVec icoThreeStrongRowFour icoThreeStrongRowFour +
      (4*Real.sqrt 5/35:ℝ) •
        vecMulVec icoThreeStrongRowFive icoThreeStrongRowFive := by
  ext i j
  simp only [icoThreeRetainedDefect, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoThreePlaneMinimum,
      icoStfHalfFrobeniusMatrix, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoThreeStrongRowOne, icoThreeStrongRowTwo,
      icoThreeStrongRowThree, icoThreeStrongRowFour,
      icoThreeStrongRowFive,
      ico_small_sq, ico_large_sq, ico_small_large_product] <;>
    ring_nf <;>
    (try simp only [ico_sqrt_five_sq, ico_sqrt_five_cubed_strong,
      ico_small_sq, ico_large_sq,
      ico_large_small_product_strong]) <;>
    norm_num <;> ring

/-- Nonnegative three-plane defect for the strong representative. -/
theorem ico_three_strong_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect 0 2 4 *ᵥ q) := by
  rw [ico_three_strong_defect_outer]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]
  positivity

/-- The actual retained readings obey the source's universal three-plane
lower bound for this representative triple. -/
theorem ico_three_strong_energy_lower_bound (Q : stfSubspace) :
    icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
      icoRetainedEnergy ({0,2,4} : Finset (Fin 6)) Q := by
  rw [ico_three_retained_energy_eq_defect 0 2 4
    (by decide) (by decide) (by decide) Q]
  have h := ico_three_strong_defect_nonneg (stfCoordinates Q)
  linarith

end Continuance.OrbitalQuadrupole
