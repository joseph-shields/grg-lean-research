import Continuance.OrbitalQuadrupole.IcosahedralTripleInformation

/-!
# PUB06 supplement: characteristic polynomials of retained triple information

The generalized determinant uses the same unnormalized STF coordinates as the
source supplement: `det(zF-G)/det(F)`.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

theorem ico_frobenius_gram_det : icoFrobeniusGram.det = 24 := by
  rw [Matrix.det_succ_row_zero (n := 4) icoFrobeniusGram]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  norm_num [icoFrobeniusGram]

private theorem ico_frobenius_gram_isUnit : IsUnit icoFrobeniusGram.det := by
  rw [ico_frobenius_gram_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

noncomputable def icoGeneralizedDetMatrix
    (G : Matrix (Fin 5) (Fin 5) ℝ) (z : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => z * icoFrobeniusGram i j - G i j

/-- Coordinate information operator in the unnormalized STF basis. -/
noncomputable def icoThreeCoordinateInformation (i j k : Fin 6) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  icoFrobeniusGram⁻¹ * icoThreeInformation i j k

/-- In the Frobenius metric, this coordinate operator has exactly the sum of
the three measured plane-readout energies. -/
theorem ico_three_coordinate_information_actual_energy
    (i j k : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFrobeniusGram *ᵥ
      (icoThreeCoordinateInformation i j k *ᵥ q)) =
      (planeReadout (stfMatrix q) (icoAxis i) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis i)) +
      (planeReadout (stfMatrix q) (icoAxis j) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis j)) +
      (planeReadout (stfMatrix q) (icoAxis k) ⬝ᵥ
        planeReadout (stfMatrix q) (icoAxis k)) := by
  have hF : icoFrobeniusGram * icoFrobeniusGram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv icoFrobeniusGram ico_frobenius_gram_isUnit
  simp only [icoThreeCoordinateInformation, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, hF, Matrix.one_mul]
  exact ico_three_information_is_actual_readout i j k q

private theorem ico_generalized_matrix_eq_mul
    (G : Matrix (Fin 5) (Fin 5) ℝ) (z : ℝ) :
    icoGeneralizedDetMatrix G z =
      icoFrobeniusGram *
        (z • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
          icoFrobeniusGram⁻¹ * G) := by
  have hF : icoFrobeniusGram * icoFrobeniusGram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv icoFrobeniusGram ico_frobenius_gram_isUnit
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, hF, Matrix.one_mul]
  ext a b
  simp [icoGeneralizedDetMatrix, Matrix.sub_apply, smul_eq_mul]

noncomputable def icoTripleSourceFactor (s z : ℝ) : ℝ :=
  (z - 3/5 - s * Real.sqrt 5 / 5) *
    (z^2 + (-6/5 + s * Real.sqrt 5 / 10) * z +
      3/10 - 3*s*Real.sqrt 5/50)^2

noncomputable def icoThreeActualGeneralizedCharacteristic
    (i j k : Fin 6) (z : ℝ) : ℝ :=
  (icoGeneralizedDetMatrix (icoThreeInformation i j k) z).det /
    icoFrobeniusGram.det

/-- The generalized determinant is the ordinary characteristic determinant
of the actual readout information operator in the unnormalized STF basis. -/
theorem ico_three_generalized_eq_coordinate_characteristic
    (i j k : Fin 6) (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic i j k z =
      (z • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
        icoThreeCoordinateInformation i j k).det := by
  unfold icoThreeActualGeneralizedCharacteristic
    icoThreeCoordinateInformation
  rw [ico_generalized_matrix_eq_mul, Matrix.det_mul,
    ico_frobenius_gram_det]
  ring

private theorem ico_sqrt_five_cubed_spectrum :
    (Real.sqrt 5)^3 = 5 * Real.sqrt 5 := by
  calc
    (Real.sqrt 5)^3 = (Real.sqrt 5)^2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [ico_sqrt_five_sq]

noncomputable def icoTripleSimpleRoot (s : ℝ) : ℝ :=
  3/5 + s * Real.sqrt 5 / 5

noncomputable def icoTripleUpperRoot (s : ℝ) : ℝ :=
  3/5 - s * Real.sqrt 5 / 20 + Real.sqrt 29 / 20

noncomputable def icoTripleLowerRoot (s : ℝ) : ℝ :=
  3/5 - s * Real.sqrt 5 / 20 - Real.sqrt 29 / 20

/-- The quadratic source factor has the two printed roots, each counted
twice in the five-dimensional characteristic polynomial. -/
theorem ico_triple_source_factor_roots (s z : ℝ)
    (hs : s^2 = 1) :
    icoTripleSourceFactor s z =
      (z - icoTripleSimpleRoot s) *
        (z - icoTripleUpperRoot s)^2 *
        (z - icoTripleLowerRoot s)^2 := by
  have h29 : (Real.sqrt 29)^2 = (29:ℝ) := by norm_num
  have hquad :
      z^2 + (-6/5 + s * Real.sqrt 5 / 10) * z +
        3/10 - 3*s*Real.sqrt 5/50 =
      (z - icoTripleUpperRoot s) *
        (z - icoTripleLowerRoot s) := by
    unfold icoTripleUpperRoot icoTripleLowerRoot
    ring_nf
    simp only [hs, ico_sqrt_five_sq, h29]
    ring
  unfold icoTripleSourceFactor icoTripleSimpleRoot
  rw [hquad]
  ring

theorem ico_negative_representative_characteristic (z : ℝ) :
    (icoGeneralizedDetMatrix icoTripleNegativeMatrix z).det =
      24 * icoTripleSourceFactor (-1) z := by
  rw [Matrix.det_succ_row_zero (n := 4)
    (icoGeneralizedDetMatrix icoTripleNegativeMatrix z)]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  simp [icoGeneralizedDetMatrix, icoFrobeniusGram,
    icoTripleNegativeMatrix, icoTripleSourceFactor]
  ring_nf
  simp only [ico_sqrt_five_sq, ico_sqrt_five_cubed_spectrum]
  ring

theorem ico_positive_representative_characteristic (z : ℝ) :
    (icoGeneralizedDetMatrix icoTriplePositiveMatrix z).det =
      24 * icoTripleSourceFactor 1 z := by
  rw [Matrix.det_succ_row_zero (n := 4)
    (icoGeneralizedDetMatrix icoTriplePositiveMatrix z)]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  simp [icoGeneralizedDetMatrix, icoFrobeniusGram,
    icoTriplePositiveMatrix, icoTripleSourceFactor]
  ring_nf

theorem ico_positive_other_representative_characteristic (z : ℝ) :
    (icoGeneralizedDetMatrix icoTriplePositiveOtherMatrix z).det =
      24 * icoTripleSourceFactor 1 z := by
  rw [Matrix.det_succ_row_zero (n := 4)
    (icoGeneralizedDetMatrix icoTriplePositiveOtherMatrix z)]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  simp [icoGeneralizedDetMatrix, icoFrobeniusGram,
    icoTriplePositiveOtherMatrix, icoTripleSourceFactor]
  ring_nf
  simp only [ico_sqrt_five_sq, ico_sqrt_five_cubed_spectrum]
  ring

theorem ico_negative_other_representative_characteristic (z : ℝ) :
    (icoGeneralizedDetMatrix icoTripleNegativeOtherMatrix z).det =
      24 * icoTripleSourceFactor (-1) z := by
  rw [Matrix.det_succ_row_zero (n := 4)
    (icoGeneralizedDetMatrix icoTripleNegativeOtherMatrix z)]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero (n := 3),
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Finset.sum_fin_eq_sum_range]
  simp [icoGeneralizedDetMatrix, icoFrobeniusGram,
    icoTripleNegativeOtherMatrix, icoTripleSourceFactor]
  ring_nf

/-- The source factorization for actual readings on printed axes 1,2,3,
expressed in the unnormalized STF coordinates by `det(zF-G)/det(F)`. -/
theorem ico_negative_actual_generalized_characteristic (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic 0 1 2 z =
      icoTripleSourceFactor (-1) z := by
  rw [icoThreeActualGeneralizedCharacteristic,
    ico_negative_information_matrix,
    ico_negative_representative_characteristic,
    ico_frobenius_gram_det]
  ring

/-- The same source factorization for actual readings on printed axes 1,3,5. -/
theorem ico_positive_actual_generalized_characteristic (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic 0 2 4 z =
      icoTripleSourceFactor 1 z := by
  rw [icoThreeActualGeneralizedCharacteristic,
    ico_positive_information_matrix,
    ico_positive_representative_characteristic,
    ico_frobenius_gram_det]
  ring

theorem ico_positive_other_actual_generalized_characteristic (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic 0 1 4 z =
      icoTripleSourceFactor 1 z := by
  rw [icoThreeActualGeneralizedCharacteristic,
    ico_positive_other_information_matrix,
    ico_positive_other_representative_characteristic,
    ico_frobenius_gram_det]
  ring

theorem ico_negative_other_actual_generalized_characteristic (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic 0 2 5 z =
      icoTripleSourceFactor (-1) z := by
  rw [icoThreeActualGeneralizedCharacteristic,
    ico_negative_other_information_matrix,
    ico_negative_other_representative_characteristic,
    ico_frobenius_gram_det]
  ring

/-- The negative-class representative's actual coordinate information
operator has the printed five eigenvalues, with the two quadratic roots
appearing twice in its characteristic determinant. -/
theorem ico_negative_coordinate_characteristic_factorization (z : ℝ) :
    (z • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      icoThreeCoordinateInformation 0 1 2).det =
      (z - icoTripleSimpleRoot (-1)) *
        (z - icoTripleUpperRoot (-1))^2 *
        (z - icoTripleLowerRoot (-1))^2 := by
  rw [← ico_three_generalized_eq_coordinate_characteristic,
    ico_negative_actual_generalized_characteristic,
    ico_triple_source_factor_roots (-1) z (by norm_num)]

/-- The corresponding printed factorization for axes 1,3,5. -/
theorem ico_positive_coordinate_characteristic_factorization (z : ℝ) :
    (z • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
      icoThreeCoordinateInformation 0 2 4).det =
      (z - icoTripleSimpleRoot 1) *
        (z - icoTripleUpperRoot 1)^2 *
        (z - icoTripleLowerRoot 1)^2 := by
  rw [← ico_three_generalized_eq_coordinate_characteristic,
    ico_positive_actual_generalized_characteristic,
    ico_triple_source_factor_roots 1 z (by norm_num)]

end Continuance.OrbitalQuadrupole
