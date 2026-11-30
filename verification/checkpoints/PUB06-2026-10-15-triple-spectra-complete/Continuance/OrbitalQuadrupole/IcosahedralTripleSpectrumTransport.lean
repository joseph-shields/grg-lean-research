import Continuance.OrbitalQuadrupole.IcosahedralTripleSpectrumSymmetry

/-!
# PUB06 supplement: transporting triple spectra

The two coordinate symmetries act by determinant-one congruences on both
Frobenius and plane information matrices. Therefore they preserve the exact
characteristic determinant of the actual retained information operator.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

private theorem ico_generalized_matrix_as_difference
    (G : Matrix (Fin 5) (Fin 5) ℝ) (z : ℝ) :
    icoGeneralizedDetMatrix G z = z • icoFrobeniusGram - G := by
  ext a b
  simp [icoGeneralizedDetMatrix, Matrix.sub_apply, smul_eq_mul]

private theorem ico_generalized_congruence
    (C G G' : Matrix (Fin 5) (Fin 5) ℝ) (z : ℝ)
    (hF : Cᵀ * icoFrobeniusGram * C = icoFrobeniusGram)
    (hG : G' = Cᵀ * G * C) :
    icoGeneralizedDetMatrix G' z =
      Cᵀ * icoGeneralizedDetMatrix G z * C := by
  rw [ico_generalized_matrix_as_difference,
    ico_generalized_matrix_as_difference, hG]
  calc
    z • icoFrobeniusGram - Cᵀ * G * C =
        z • (Cᵀ * icoFrobeniusGram * C) - Cᵀ * G * C := by rw [hF]
    _ = Cᵀ * (z • icoFrobeniusGram - G) * C := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]

private theorem ico_generalized_congruence_det
    (C G G' : Matrix (Fin 5) (Fin 5) ℝ) (z : ℝ)
    (hF : Cᵀ * icoFrobeniusGram * C = icoFrobeniusGram)
    (hG : G' = Cᵀ * G * C)
    (hC : C.det = 1) :
    (icoGeneralizedDetMatrix G' z).det =
      (icoGeneralizedDetMatrix G z).det := by
  rw [ico_generalized_congruence C G G' z hF hG,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC]
  ring

theorem ico_cycle_triple_characteristic (i j k : Fin 6) (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic
        (icoCycleIndex i) (icoCycleIndex j) (icoCycleIndex k) z =
      icoThreeActualGeneralizedCharacteristic i j k z := by
  unfold icoThreeActualGeneralizedCharacteristic
  rw [ico_generalized_congruence_det icoCycleCoordinateMatrix
    (icoThreeInformation i j k)
    (icoThreeInformation (icoCycleIndex i) (icoCycleIndex j)
      (icoCycleIndex k)) z
    ico_cycle_frobenius_congruence
    (ico_cycle_three_information_congruence i j k)
    ico_cycle_coordinate_matrix_det]

theorem ico_flip_triple_characteristic (i j k : Fin 6) (z : ℝ) :
    icoThreeActualGeneralizedCharacteristic
        (icoFlipZIndex i) (icoFlipZIndex j) (icoFlipZIndex k) z =
      icoThreeActualGeneralizedCharacteristic i j k z := by
  unfold icoThreeActualGeneralizedCharacteristic
  rw [ico_generalized_congruence_det icoFlipCoordinateMatrix
    (icoThreeInformation i j k)
    (icoThreeInformation (icoFlipZIndex i) (icoFlipZIndex j)
      (icoFlipZIndex k)) z
    ico_flip_frobenius_congruence
    (ico_flip_three_information_congruence i j k)
    ico_flip_coordinate_matrix_det]

end Continuance.OrbitalQuadrupole
