import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneCoordinates

/-!
# PUB06 Corollary 5.2: the other sharp three-retained class

Retaining printed axes 1, 2 and 3 also attains the source's worst-three-plane
constant. A five-square factorization avoids opaque characteristic roots.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private noncomputable def icoThreeOtherRowOne : Fin 5 → ℝ :=
  ![Real.sqrt 5/5,-Real.sqrt 5/5,1,0,0]
private noncomputable def icoThreeOtherRowTwo : Fin 5 → ℝ :=
  ![1,(3+Real.sqrt 5)/2,0,0,0]
private noncomputable def icoThreeOtherRowThree : Fin 5 → ℝ :=
  ![0,0,0,1,1]
private noncomputable def icoThreeOtherRowFour : Fin 5 → ℝ :=
  ![0,0,0,1,0]
private noncomputable def icoThreeOtherRowFive : Fin 5 → ℝ :=
  ![0,0,0,0,1]

private theorem ico_sqrt_five_cubed_other :
    (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]

private theorem ico_sqrt_five_fifth_other :
    (Real.sqrt 5)^5 = 25 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^5 = ((Real.sqrt 5)^2)^2 * Real.sqrt 5 := by ring
    _ = 25 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]; norm_num

private theorem ico_large_small_product_other :
    icoLarge * icoSmall = Real.sqrt 5 / 5 := by
  rw [mul_comm, ico_small_large_product]

/-- Exact five-square matrix certificate for retained axes 1, 2 and 3. -/
theorem ico_three_other_worst_defect_outer :
    icoThreeRetainedDefect 0 1 2 =
      (Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeOtherRowOne icoThreeOtherRowOne +
      ((-15+9*Real.sqrt 5)/25:ℝ) •
        vecMulVec icoThreeOtherRowTwo icoThreeOtherRowTwo +
      (Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeOtherRowThree icoThreeOtherRowThree +
      (3*(1+Real.sqrt 5)/10:ℝ) •
        vecMulVec icoThreeOtherRowFour icoThreeOtherRowFour +
      (3*(Real.sqrt 5-1)/10:ℝ) •
        vecMulVec icoThreeOtherRowFive icoThreeOtherRowFive := by
  ext i j
  simp only [icoThreeRetainedDefect, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoThreePlaneMinimum,
      icoStfHalfFrobeniusMatrix, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoThreeOtherRowOne, icoThreeOtherRowTwo,
      icoThreeOtherRowThree, icoThreeOtherRowFour,
      icoThreeOtherRowFive,
      ico_small_sq, ico_large_sq, ico_small_large_product] <;>
    ring_nf <;>
    (try simp only [ico_sqrt_five_sq, ico_sqrt_five_cubed_other,
      ico_small_sq, ico_large_sq,
      ico_large_small_product_other]) <;>
    norm_num <;> ring

/-- A positive-norm integral-and-root tensor has zero defect. -/
theorem ico_three_other_worst_zero_witness :
    let q : Fin 5 → ℝ :=
      ![-(3+Real.sqrt 5),2,Real.sqrt 5+1,0,0]
    q ⬝ᵥ (icoThreeRetainedDefect 0 1 2 *ᵥ q) = 0 ∧
    (stfMatrix q * stfMatrix q).trace = 36+12*Real.sqrt 5 := by
  dsimp
  constructor
  · rw [ico_three_other_worst_defect_outer]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]
    norm_num [icoThreeOtherRowOne, icoThreeOtherRowTwo,
      icoThreeOtherRowThree, icoThreeOtherRowFour,
      icoThreeOtherRowFive, dotProduct, Fin.sum_univ_succ]
    ring_nf
    simp only [ico_sqrt_five_cubed_other,
      ico_sqrt_five_fifth_other]
    ring
  · rw [stf_frobenius_sq_coordinates]
    norm_num
    ring_nf
    rw [ico_sqrt_five_sq]
    ring

theorem ico_three_other_worst_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect 0 1 2 *ᵥ q) := by
  have hs : (5/3:ℝ) < Real.sqrt 5 := by
    nlinarith [ico_sqrt_five_sq, Real.sqrt_nonneg (5:ℝ)]
  have hcoeff : (0:ℝ) ≤ (-15+9*Real.sqrt 5)/25 := by
    nlinarith
  rw [ico_three_other_worst_defect_outer]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]
  have hroot : (0:ℝ) ≤ Real.sqrt 5 / 5 := by positivity
  have hfour : (0:ℝ) ≤ 3*(1+Real.sqrt 5)/10 := by positivity
  have hfive : (0:ℝ) ≤ 3*(Real.sqrt 5-1)/10 := by
    nlinarith
  have ha := mul_nonneg hroot (sq_nonneg (q ⬝ᵥ icoThreeOtherRowOne))
  have hb := mul_nonneg hcoeff (sq_nonneg (q ⬝ᵥ icoThreeOtherRowTwo))
  have hc := mul_nonneg hroot (sq_nonneg (q ⬝ᵥ icoThreeOtherRowThree))
  have hd := mul_nonneg hfour (sq_nonneg (q ⬝ᵥ icoThreeOtherRowFour))
  have he := mul_nonneg hfive (sq_nonneg (q ⬝ᵥ icoThreeOtherRowFive))
  linarith

/-- This printed triple attains the sharp worst-three-plane constant. -/
theorem ico_three_other_worst_min_sensitivity :
    (∀ Q : stfSubspace,
      icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
        icoRetainedEnergy ({0,1,2} : Finset (Fin 6)) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy ({0,1,2} : Finset (Fin 6)) Q =
        icoThreePlaneMinimum * (Q.val * Q.val).trace) := by
  exact ico_three_retained_min_of_defect_certificate
    0 1 2 (by decide) (by decide) (by decide)
    ico_three_other_worst_defect_nonneg
    ![-(3+Real.sqrt 5),2,Real.sqrt 5+1,0,0]
    ico_three_other_worst_zero_witness.1
    (by rw [ico_three_other_worst_zero_witness.2]; positivity)

end Continuance.OrbitalQuadrupole
