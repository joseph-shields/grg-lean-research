import Continuance.OrbitalQuadrupole.IcosahedralFourPlaneSameFamily

/-! Exact certificate for one cross-coordinate-family two-axis erasure. -/

namespace Continuance.OrbitalQuadrupole
open Matrix

private noncomputable def icoS : ℝ := Real.sqrt 5

private theorem ico_sqrt_five_fourth : (Real.sqrt 5)^4 = (25:ℝ) := by
  calc
    (Real.sqrt 5)^4 = ((Real.sqrt 5)^2)^2 := by ring
    _ = 25 := by rw [ico_sqrt_five_sq]; norm_num

/-- The first cross-family erased pair has this exact physical-readout defect matrix. -/
theorem ico_cross_pair_defect_matrix :
    icoFourRetainedDefect 0 2 =
      ![![(6/5:ℝ), 3/5, -1/5, 0, -1/5],
        ![3/5, 3/5, 1/5, 0, -2/5],
        ![-1/5, 1/5, 9/10+icoS/10, -icoS/5, 0],
        ![0, 0, -icoS/5, 3/5, -icoS/5],
        ![-1/5, -2/5, 0, -icoS/5, 9/10-icoS/10]] := by
  ext i j
  simp only [icoFourRetainedDefect, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoStfHalfFrobeniusMatrix,
      icoPlaneInfoMatrix, icoFirstCoefficient, icoTangentCoefficient,
      icoS, Matrix.vecMulVec, ico_small_sq, ico_large_sq,
      ico_small_large_product] <;>
    ring_nf <;>
    simp only [ico_sqrt_five_sq, ico_small_sq, ico_large_sq,
      mul_comm icoLarge icoSmall, ico_small_large_product] <;>
    norm_num <;> ring

private noncomputable def icoCrossRowOne : Fin 5 → ℝ :=
  ![1,1/2,-1/6,0,-1/6]
private noncomputable def icoCrossRowTwo : Fin 5 → ℝ :=
  ![0,1,1,0,-1]
private noncomputable def icoCrossRowThree : Fin 5 → ℝ :=
  ![0,0,-icoS/3,1,-icoS/3]
private noncomputable def icoCrossRowFour : Fin 5 → ℝ :=
  ![0,0,1+3*icoS/5,0,1-3*icoS/5]

/-- Exact rank-one decomposition of the first cross-family defect. -/
theorem ico_cross_pair_defect_outer :
    icoFourRetainedDefect 0 2 =
      (6/5:ℝ) • vecMulVec icoCrossRowOne icoCrossRowOne +
      (3/10:ℝ) • vecMulVec icoCrossRowTwo icoCrossRowTwo +
      (3/5:ℝ) • vecMulVec icoCrossRowThree icoCrossRowThree +
      (1/12:ℝ) • vecMulVec icoCrossRowFour icoCrossRowFour := by
  rw [ico_cross_pair_defect_matrix]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [icoCrossRowOne, icoCrossRowTwo,
      icoCrossRowThree, icoCrossRowFour, icoS,
      Matrix.vecMulVec, Matrix.add_apply, Matrix.smul_apply] <;>
    ring_nf <;>
    (try simp only [ico_sqrt_five_sq]) <;>
    norm_num <;> ring

/-- The quadratic form of a rank-one real outer product is a square. -/
theorem ico_outer_square (r q : Fin 5 → ℝ) :
    q ⬝ᵥ (vecMulVec r r *ᵥ q) = (q ⬝ᵥ r)^2 := by
  simp [Matrix.vecMulVec_mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- Four short squares certify the first cross-family defect. -/
theorem ico_cross_pair_defect_sos (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect 0 2 *ᵥ q) =
      (6/5:ℝ)*(q ⬝ᵥ icoCrossRowOne)^2 +
      (3/10:ℝ)*(q ⬝ᵥ icoCrossRowTwo)^2 +
      (3/5:ℝ)*(q ⬝ᵥ icoCrossRowThree)^2 +
      (1/12:ℝ)*(q ⬝ᵥ icoCrossRowFour)^2 := by
  rw [ico_cross_pair_defect_outer]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ico_outer_square]

theorem ico_cross_pair_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoFourRetainedDefect 0 2 *ᵥ q) := by
  rw [ico_cross_pair_defect_sos]
  positivity

/-- A rational-and-sqrt-five STF coordinate witness has positive norm and
zero defect for the first cross-family pair. -/
theorem ico_cross_pair_zero_witness :
    let q : Fin 5 → ℝ :=
      ![icoS-5, 10, 3*icoS-5, 10, 3*icoS+5]
    q ⬝ᵥ (icoFourRetainedDefect 0 2 *ᵥ q) = 0 ∧
    (stfMatrix q * stfMatrix q).trace = 640 := by
  dsimp
  constructor
  · rw [ico_cross_pair_defect_sos]
    simp [icoCrossRowOne, icoCrossRowTwo,
      icoCrossRowThree, icoCrossRowFour,
      dotProduct, Fin.sum_univ_succ]
    dsimp [icoS]
    ring_nf
    simp only [ico_sqrt_five_sq, ico_sqrt_five_fourth]
    ring
  · rw [stf_frobenius_sq_coordinates]
    dsimp [icoS]
    ring_nf
    simp only [ico_sqrt_five_sq]
    norm_num

theorem ico_cross_pair_certificate :
    (∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoFourRetainedDefect 0 2 *ᵥ q)) ∧
    (∃ q : Fin 5 → ℝ,
      q ⬝ᵥ (icoFourRetainedDefect 0 2 *ᵥ q) = 0 ∧
      0 < (stfMatrix q * stfMatrix q).trace) := by
  refine ⟨ico_cross_pair_defect_nonneg, ⟨
    ![icoS-5, 10, 3*icoS-5, 10, 3*icoS+5],
    ico_cross_pair_zero_witness.1, ?_⟩⟩
  rw [ico_cross_pair_zero_witness.2]
  norm_num

/-- Sharp 2/5 four-retained sensitivity for erased printed axes 1 and 3. -/
theorem ico_cross_pair_four_retained_min_sensitivity :
    (∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({0,2} : Finset (Fin 6))) Q) ∧
    (∃ Q : stfSubspace,
      0 < (Q.val * Q.val).trace ∧
      icoRetainedEnergy (Finset.univ \ ({0,2} : Finset (Fin 6))) Q =
        (2/5:ℝ) * (Q.val * Q.val).trace) := by
  exact ico_four_retained_min_of_defect_certificate
    0 2 (by decide) ico_cross_pair_defect_nonneg
    ![icoS-5, 10, 3*icoS-5, 10, 3*icoS+5]
    ico_cross_pair_zero_witness.1
    (by rw [ico_cross_pair_zero_witness.2]; norm_num)

end Continuance.OrbitalQuadrupole
