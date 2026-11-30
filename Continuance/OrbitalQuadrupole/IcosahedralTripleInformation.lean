import Continuance.OrbitalQuadrupole.IcosahedralTripleSigns

/-!
# PUB06 supplement: exact three-plane information matrices

These matrices use the source's five STF coordinate variables. Their bilinear
forms are sums of the actual plane-reading energies; the Frobenius Gram
matrix has the printed five-coordinate Frobenius quadratic form. The source's characteristic
polynomial is the generalized determinant `det(zF-G)/det(F)`.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix
set_option maxHeartbeats 800000

noncomputable def icoThreeInformation (i j k : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  icoPlaneInfoMatrix i + icoPlaneInfoMatrix j + icoPlaneInfoMatrix k

theorem ico_three_information_is_actual_readout
    (i j k : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoThreeInformation i j k *ᵥ q) =
      (planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i)) +
      (planeReadout (stfMatrix q) (icoAxis j) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis j)) +
      (planeReadout (stfMatrix q) (icoAxis k) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis k)) := by
  simp only [icoThreeInformation, Matrix.add_mulVec, dotProduct_add]
  rw [ico_plane_info_matrix_is_actual_readout,
    ico_plane_info_matrix_is_actual_readout,
    ico_plane_info_matrix_is_actual_readout]

noncomputable def icoFrobeniusGram : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(2:ℝ),1,0,0,0],
    ![1,2,0,0,0],
    ![0,0,2,0,0],
    ![0,0,0,2,0],
    ![0,0,0,0,2]]

/-- Representative of the negative orientation class, printed axes 1,2,3. -/
noncomputable def icoTripleNegativeMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(3/5:ℝ),3/5,1/5,0,0],
    ![3/5,9/5,-1/5,0,0],
    ![1/5,-1/5,6/5-Real.sqrt 5/5,0,0],
    ![0,0,0,3/2+Real.sqrt 5/10,Real.sqrt 5/5],
    ![0,0,0,Real.sqrt 5/5,9/10+Real.sqrt 5/10]]

/-- Representative of the positive orientation class, printed axes 1,3,5. -/
noncomputable def icoTriplePositiveMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(6/5:ℝ),3/5,1/5,-2/5,1/5],
    ![3/5,6/5,-1/5,-1/5,2/5],
    ![1/5,-1/5,6/5,Real.sqrt 5/5,Real.sqrt 5/5],
    ![-2/5,-1/5,Real.sqrt 5/5,6/5,Real.sqrt 5/5],
    ![1/5,2/5,Real.sqrt 5/5,Real.sqrt 5/5,6/5]]

/-- The other positive symmetry orbit, printed axes 1,2,5. -/
noncomputable def icoTriplePositiveOtherMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(6/5:ℝ),6/5,0,-2/5,0],
    ![6/5,9/5,0,-1/5,0],
    ![0,0,3/2-Real.sqrt 5/10,0,Real.sqrt 5/5],
    ![-2/5,-1/5,0,6/5+Real.sqrt 5/5,0],
    ![0,0,Real.sqrt 5/5,0,9/10-Real.sqrt 5/10]]

/-- The other negative symmetry orbit, printed axes 1,3,6. -/
noncomputable def icoTripleNegativeOtherMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![(6/5:ℝ),3/5,1/5,2/5,1/5],
    ![3/5,6/5,-1/5,1/5,2/5],
    ![1/5,-1/5,6/5,Real.sqrt 5/5,-Real.sqrt 5/5],
    ![2/5,1/5,Real.sqrt 5/5,6/5,Real.sqrt 5/5],
    ![1/5,2/5,-Real.sqrt 5/5,Real.sqrt 5/5,6/5]]

private theorem ico_product_squared :
    (icoSmall * icoLarge)^2 = (1/5:ℝ) := by
  rw [ico_small_large_product]
  nlinarith [ico_sqrt_five_sq]

private theorem ico_difference_squared :
    (icoLarge^2 - icoSmall^2)^2 = (1/5:ℝ) := by
  rw [ico_large_small_sq_difference]
  nlinarith [ico_sqrt_five_sq]

private theorem ico_product_times_difference :
    (icoSmall * icoLarge) * (icoLarge^2 - icoSmall^2) = (1/5:ℝ) := by
  rw [ico_small_large_product, ico_large_small_sq_difference]
  nlinarith [ico_sqrt_five_sq]

theorem ico_frobenius_gram_quadratic (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFrobeniusGram *ᵥ q) =
      (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates]
  simp [icoFrobeniusGram, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ]
  ring

/-- Actual three-plane information matrix for source axes 1,2,3. -/
theorem ico_negative_information_matrix :
    icoThreeInformation 0 1 2 = icoTripleNegativeMatrix := by
  have hp := ico_small_large_product
  have hd := ico_large_small_sq_difference
  have hs := ico_small_sq
  have hl := ico_large_sq
  have hpp := ico_product_squared
  have hdd := ico_difference_squared
  have hpd := ico_product_times_difference
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [icoThreeInformation, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoTripleNegativeMatrix, Matrix.vecMulVec_apply,
      hp, hd, hs, hl, hpp, hdd, hpd] <;>
    ring_nf <;>
    nlinarith [ico_sqrt_five_sq]

/-- Actual three-plane information matrix for source axes 1,3,5. -/
theorem ico_positive_information_matrix :
    icoThreeInformation 0 2 4 = icoTriplePositiveMatrix := by
  have hp := ico_small_large_product
  have hd := ico_large_small_sq_difference
  have hs := ico_small_sq
  have hl := ico_large_sq
  have hpp := ico_product_squared
  have hdd := ico_difference_squared
  have hpd := ico_product_times_difference
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [icoThreeInformation, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoTriplePositiveMatrix, Matrix.vecMulVec_apply,
      hp, hd, hs, hl, hpp, hdd, hpd] <;>
    ring_nf <;>
    nlinarith [ico_sqrt_five_sq]

theorem ico_positive_other_information_matrix :
    icoThreeInformation 0 1 4 = icoTriplePositiveOtherMatrix := by
  have hp := ico_small_large_product
  have hd := ico_large_small_sq_difference
  have hs := ico_small_sq
  have hl := ico_large_sq
  have hpp := ico_product_squared
  have hdd := ico_difference_squared
  have hpd := ico_product_times_difference
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [icoThreeInformation, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoTriplePositiveOtherMatrix, Matrix.vecMulVec_apply,
      hp, hd, hs, hl, hpp, hdd, hpd] <;>
    ring_nf <;>
    nlinarith [ico_sqrt_five_sq]

theorem ico_negative_other_information_matrix :
    icoThreeInformation 0 2 5 = icoTripleNegativeOtherMatrix := by
  have hp := ico_small_large_product
  have hd := ico_large_small_sq_difference
  have hs := ico_small_sq
  have hl := ico_large_sq
  have hpp := ico_product_squared
  have hdd := ico_difference_squared
  have hpd := ico_product_times_difference
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [icoThreeInformation, icoPlaneInfoMatrix,
      icoFirstCoefficient, icoTangentCoefficient,
      icoTripleNegativeOtherMatrix, Matrix.vecMulVec_apply,
      hp, hd, hs, hl, hpp, hdd, hpd] <;>
    ring_nf <;>
    nlinarith [ico_sqrt_five_sq]

end Continuance.OrbitalQuadrupole
