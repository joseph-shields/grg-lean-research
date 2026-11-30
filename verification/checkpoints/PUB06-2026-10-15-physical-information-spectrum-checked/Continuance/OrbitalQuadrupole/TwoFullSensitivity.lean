import Continuance.OrbitalQuadrupole.OneFullRank
import Mathlib.LinearAlgebra.CrossProduct

/-!
# PUB06 Proposition 4.2: full-vector information, first bridge

The source begins with the squared norm of the actual two-vector readout.
This file binds it to the printed trace expression and proves the three
eigenvector equations for the three-by-three normal Gram matrix.
The five-dimensional STF information-operator spectrum remains separate.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Squared Euclidean norm of the two actual full-vector readings. -/
def twoFullReadingNormSquared (n m : Vector3) (Q : stfSubspace) : ℝ :=
  (Q.val *ᵥ n) ⬝ᵥ (Q.val *ᵥ n) +
    (Q.val *ᵥ m) ⬝ᵥ (Q.val *ᵥ m)

/-- The source's sum of the two normal outer products. -/
def twoFullNormalGram (n m : Vector3) : Tensor3 :=
  vecMulVec n n + vecMulVec m m

theorem one_full_reading_norm_trace (n : Vector3) (Q : stfSubspace) :
    (Q.val *ᵥ n) ⬝ᵥ (Q.val *ᵥ n) =
      ((Q.val * Q.val) * vecMulVec n n).trace := by
  have hsym := (show Q.val.IsSymm from Q.property.1)
  have hcomm : n ⬝ᵥ (Q.val *ᵥ (Q.val *ᵥ n)) =
      (Q.val *ᵥ n) ⬝ᵥ (Q.val *ᵥ n) := hsym.dotProduct_mulVec_comm
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  rw [← Matrix.mulVec_mulVec]
  calc
    (Q.val *ᵥ n) ⬝ᵥ (Q.val *ᵥ n) =
        n ⬝ᵥ (Q.val *ᵥ (Q.val *ᵥ n)) := hcomm.symm
    _ = (Q.val *ᵥ (Q.val *ᵥ n)) ⬝ᵥ n := dotProduct_comm _ _

/-- The source's opening trace identity for the actual readout map. -/
theorem two_full_reading_norm_trace (n m : Vector3) (Q : stfSubspace) :
    twoFullReadingNormSquared n m Q =
      ((Q.val * Q.val) * twoFullNormalGram n m).trace := by
  simp [twoFullReadingNormSquared, twoFullNormalGram, Matrix.mul_add,
    Matrix.trace_add, one_full_reading_norm_trace]

theorem two_full_normal_gram_action (n m x : Vector3) :
    twoFullNormalGram n m *ᵥ x = (n ⬝ᵥ x) • n + (m ⬝ᵥ x) • m := by
  ext i
  fin_cases i <;>
    simp [twoFullNormalGram, Matrix.vecMulVec,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
  all_goals ring

theorem two_full_normal_gram_plus_eigenvector (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullNormalGram n m *ᵥ (n + m) =
      (1 + n ⬝ᵥ m) • (n + m) := by
  rw [two_full_normal_gram_action]
  ext i
  simp [dotProduct_add, hn, hm, dotProduct_comm,
    Pi.add_apply, Pi.smul_apply]
  ring

theorem two_full_normal_gram_minus_eigenvector (n m : Vector3)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    twoFullNormalGram n m *ᵥ (n - m) =
      (1 - n ⬝ᵥ m) • (n - m) := by
  rw [two_full_normal_gram_action]
  ext i
  simp [dotProduct_sub, hn, hm, dotProduct_comm,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  ring

theorem two_full_normal_gram_cross_kernel (n m : Vector3) :
    twoFullNormalGram n m *ᵥ (n ⨯₃ m) = 0 := by
  rw [two_full_normal_gram_action]
  simp

end Continuance.OrbitalQuadrupole
