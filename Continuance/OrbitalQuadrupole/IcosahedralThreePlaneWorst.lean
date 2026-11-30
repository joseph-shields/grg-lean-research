import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneCoordinates

/-!
# PUB06 Corollary 5.2: a sharp three-retained triple

Retaining printed axes 1, 3 and 6 attains the source's worst-three-plane
sensitivity. Four short rank-one factors certify its exact lower bound.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private theorem ico_sqrt_five_cubed :
    (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]

private theorem ico_large_small_product :
    icoLarge * icoSmall = Real.sqrt 5 / 5 := by
  rw [mul_comm, ico_small_large_product]

private noncomputable def icoThreeWorstRowOne : Fin 5 → ℝ :=
  ![1,1/2,Real.sqrt 5/10,Real.sqrt 5/5,Real.sqrt 5/10]
private noncomputable def icoThreeWorstRowTwo : Fin 5 → ℝ :=
  ![0,1,-Real.sqrt 5/5,0,Real.sqrt 5/5]
private noncomputable def icoThreeWorstRowThree : Fin 5 → ℝ :=
  ![0,0,1,1/2,-1/2]
private noncomputable def icoThreeWorstRowFour : Fin 5 → ℝ :=
  ![0,0,0,1,1]

/-- Exact rank-one factorization of retained energy above the proposed
three-plane worst-subset minimum for axes 1, 3 and 6. -/
theorem ico_three_worst_defect_outer :
    icoThreeRetainedDefect 0 2 5 =
      (2*Real.sqrt 5/5:ℝ) •
        vecMulVec icoThreeWorstRowOne icoThreeWorstRowOne +
      (3*Real.sqrt 5/10:ℝ) •
        vecMulVec icoThreeWorstRowTwo icoThreeWorstRowTwo +
      (8*Real.sqrt 5/25:ℝ) •
        vecMulVec icoThreeWorstRowThree icoThreeWorstRowThree +
      (6*Real.sqrt 5/25:ℝ) •
        vecMulVec icoThreeWorstRowFour icoThreeWorstRowFour := by
  ext i j
  simp only [icoThreeRetainedDefect, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoThreePlaneMinimum,
      icoStfHalfFrobeniusMatrix, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoThreeWorstRowOne, icoThreeWorstRowTwo,
      icoThreeWorstRowThree, icoThreeWorstRowFour,
      ico_small_sq, ico_large_sq, ico_small_large_product] <;>
    ring_nf <;>
    (try simp only [ico_sqrt_five_sq, ico_sqrt_five_cubed,
      ico_small_sq, ico_large_sq,
      ico_large_small_product]) <;>
    norm_num <;> ring

/-- The retained information gap is four nonnegative squares. -/
theorem ico_three_worst_defect_sos (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoThreeRetainedDefect 0 2 5 *ᵥ q) =
      (2*Real.sqrt 5/5:ℝ) * (q ⬝ᵥ icoThreeWorstRowOne)^2 +
      (3*Real.sqrt 5/10:ℝ) * (q ⬝ᵥ icoThreeWorstRowTwo)^2 +
      (8*Real.sqrt 5/25:ℝ) * (q ⬝ᵥ icoThreeWorstRowThree)^2 +
      (6*Real.sqrt 5/25:ℝ) * (q ⬝ᵥ icoThreeWorstRowFour)^2 := by
  rw [ico_three_worst_defect_outer]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]

theorem ico_three_worst_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect 0 2 5 *ᵥ q) := by
  rw [ico_three_worst_defect_sos]
  positivity

/-- A small integral coordinate tensor attains the exact lower bound. -/
theorem ico_three_worst_zero_witness :
    let q : Fin 5 → ℝ := ![0,0,-1,1,-1]
    q ⬝ᵥ (icoThreeRetainedDefect 0 2 5 *ᵥ q) = 0 ∧
    (stfMatrix q * stfMatrix q).trace = 6 := by
  dsimp
  constructor
  · rw [ico_three_worst_defect_sos]
    norm_num [icoThreeWorstRowOne, icoThreeWorstRowTwo,
      icoThreeWorstRowThree, icoThreeWorstRowFour,
      dotProduct, Fin.sum_univ_succ]
    ring
  · rw [stf_frobenius_sq_coordinates]
    norm_num

/-- Sharp worst-three-plane sensitivity is attained on printed axes 1, 3, 6. -/
theorem ico_three_worst_min_sensitivity :
    (∀ Q : stfSubspace,
      icoThreePlaneMinimum * (Q.val * Q.val).trace ≤
        icoRetainedEnergy ({0,2,5} : Finset (Fin 6)) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy ({0,2,5} : Finset (Fin 6)) Q =
        icoThreePlaneMinimum * (Q.val * Q.val).trace) := by
  exact ico_three_retained_min_of_defect_certificate
    0 2 5 (by decide) (by decide) (by decide)
    ico_three_worst_defect_nonneg ![0,0,-1,1,-1]
    ico_three_worst_zero_witness.1
    (by rw [ico_three_worst_zero_witness.2]; norm_num)

end Continuance.OrbitalQuadrupole
