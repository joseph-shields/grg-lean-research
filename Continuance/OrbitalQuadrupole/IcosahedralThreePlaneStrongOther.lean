import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneCoordinates

/-!
# PUB06 Corollary 5.2: the second stronger three-retained triple

Retaining printed axes 1, 2 and 5 has a positive five-square defect above
the manuscript's worst-three-plane sensitivity.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private noncomputable def icoThreeStrongOtherRowOne : Fin 5 → ℝ :=
  ![1,1/2+3*Real.sqrt 5/10,0,-Real.sqrt 5/5,0]
private noncomputable def icoThreeStrongOtherRowTwo : Fin 5 → ℝ :=
  ![0,1,0,1,0]
private noncomputable def icoThreeStrongOtherRowThree : Fin 5 → ℝ :=
  ![0,0,1,0,(5-Real.sqrt 5)/6]
private noncomputable def icoThreeStrongOtherRowFour : Fin 5 → ℝ :=
  ![0,0,0,1,0]
private noncomputable def icoThreeStrongOtherRowFive : Fin 5 → ℝ :=
  ![0,0,0,0,1]

private theorem ico_sqrt_five_cubed_strong_other :
    (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]

private theorem ico_large_small_product_strong_other :
    icoLarge * icoSmall = Real.sqrt 5 / 5 := by
  rw [mul_comm, ico_small_large_product]

/-- Exact five-square matrix certificate for retained axes 1, 2 and 5. -/
theorem ico_three_strong_other_defect_outer :
    icoThreeRetainedDefect 0 1 4 =
      (2*Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeStrongOtherRowOne icoThreeStrongOtherRowOne +
      (3*Real.sqrt 5/25:ℝ) •
        vecMulVec icoThreeStrongOtherRowTwo icoThreeStrongOtherRowTwo +
      (3*(1+Real.sqrt 5)/10:ℝ) •
        vecMulVec icoThreeStrongOtherRowThree icoThreeStrongOtherRowThree +
      (2*Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeStrongOtherRowFour icoThreeStrongOtherRowFour +
      (2*(Real.sqrt 5-1)/15:ℝ) •
        vecMulVec icoThreeStrongOtherRowFive icoThreeStrongOtherRowFive := by
  ext i j
  simp only [icoThreeRetainedDefect, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoThreePlaneMinimum,
      icoStfHalfFrobeniusMatrix, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoThreeStrongOtherRowOne, icoThreeStrongOtherRowTwo,
      icoThreeStrongOtherRowThree, icoThreeStrongOtherRowFour,
      icoThreeStrongOtherRowFive,
      ico_small_sq, ico_large_sq, ico_small_large_product] <;>
    ring_nf <;>
    (try simp only [ico_sqrt_five_sq,
      ico_sqrt_five_cubed_strong_other,
      ico_small_sq, ico_large_sq,
      ico_large_small_product_strong_other]) <;>
    norm_num <;> ring

/-- Nonnegative defect for the second stronger representative. -/
theorem ico_three_strong_other_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect 0 1 4 *ᵥ q) := by
  have hs : (1:ℝ) < Real.sqrt 5 := by
    nlinarith [ico_sqrt_five_sq, Real.sqrt_nonneg (5:ℝ)]
  rw [ico_three_strong_other_defect_outer]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]
  have hroot : (0:ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hlast : (0:ℝ) ≤ 2*(Real.sqrt 5-1)/15 := by nlinarith
  have ha := mul_nonneg (by positivity : (0:ℝ) ≤ 2*Real.sqrt 5/5)
    (sq_nonneg (q ⬝ᵥ icoThreeStrongOtherRowOne))
  have hb := mul_nonneg (by positivity : (0:ℝ) ≤ 3*Real.sqrt 5/25)
    (sq_nonneg (q ⬝ᵥ icoThreeStrongOtherRowTwo))
  have hc := mul_nonneg (by positivity : (0:ℝ) ≤ 3*(1+Real.sqrt 5)/10)
    (sq_nonneg (q ⬝ᵥ icoThreeStrongOtherRowThree))
  have hd := mul_nonneg (by positivity : (0:ℝ) ≤ 2*Real.sqrt 5/5)
    (sq_nonneg (q ⬝ᵥ icoThreeStrongOtherRowFour))
  have he := mul_nonneg hlast
    (sq_nonneg (q ⬝ᵥ icoThreeStrongOtherRowFive))
  linarith

/-- The actual retained readings meet the universal three-plane lower bound. -/
theorem ico_three_strong_other_energy_lower_bound (Q : stfSubspace) :
    icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
      icoRetainedEnergy ({0,1,4} : Finset (Fin 6)) Q := by
  rw [ico_three_retained_energy_eq_defect 0 1 4
    (by decide) (by decide) (by decide) Q]
  have h := ico_three_strong_other_defect_nonneg (stfCoordinates Q)
  linarith

end Continuance.OrbitalQuadrupole
