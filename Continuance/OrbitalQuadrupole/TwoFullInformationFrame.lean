import Continuance.OrbitalQuadrupole.TwoFullInformationEigenbasis
import Continuance.OrbitalQuadrupole.TwoFullRotatedInverse

/-!
# PUB06 Proposition 4.2: orthogonal transport of the actual information form

Simultaneous physical rotations preserve the actual squared two-vector readout
and the Frobenius norm of the STF tensor. The normal Gram matrix transforms
by conjugation. Constructing the particular diagonalizing rotation for an
arbitrary pair of unit normals remains open.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem two_full_reading_norm_orthogonal_invariant
    (E : Tensor3) (hE : E.transpose * E = 1)
    (n m : Vector3) (Q : stfSubspace) :
    twoFullReadingNormSquared (E *ᵥ n) (E *ᵥ m)
      (rotatePrintedTensor E hE Q) =
    twoFullReadingNormSquared n m Q := by
  unfold twoFullReadingNormSquared
  rw [rotated_stf_readout E hE Q n, rotated_stf_readout E hE Q m]
  rw [rotated_dotProduct E hE, rotated_dotProduct E hE]

theorem two_full_normal_gram_rotates (E : Tensor3) (n m : Vector3) :
    twoFullNormalGram (E *ᵥ n) (E *ᵥ m) =
      E * twoFullNormalGram n m * E.transpose := by
  simp [twoFullNormalGram, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem two_full_frobenius_norm_orthogonal_invariant
    (E : Tensor3) (hE : E.transpose * E = 1) (Q : stfSubspace) :
    ((rotatePrintedTensor E hE Q).val *
      (rotatePrintedTensor E hE Q).val).trace =
      (Q.val * Q.val).trace := by
  have hmatrix : (E * Q.val * E.transpose) *
      (E * Q.val * E.transpose) =
      E * (Q.val * Q.val) * E.transpose := by
    calc
      (E * Q.val * E.transpose) * (E * Q.val * E.transpose) =
          E * Q.val * (E.transpose * E) * Q.val * E.transpose := by
            simp [Matrix.mul_assoc]
      _ = E * (Q.val * Q.val) * E.transpose := by
        simp [hE, Matrix.mul_assoc]
  change ((E * Q.val * E.transpose) *
    (E * Q.val * E.transpose)).trace = (Q.val * Q.val).trace
  rw [hmatrix, Matrix.trace_mul_cycle]
  simp [hE]

end Continuance.OrbitalQuadrupole
