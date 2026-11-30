import Continuance.OrbitalQuadrupole.TwoFullCoordinateInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# PUB06 Theorem 4.1: rotating the coordinate inverse

An orthogonal matrix `E` turns the printed coordinate tensor into `E Q Eᵀ`.
The conjugated tensor remains STF, its full readings rotate with `E`, and
the symmetry compatibility equation is invariant under that rotation.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Orthogonal conjugation preserves the source's STF tensor conditions. -/
theorem rotated_stf (E : Tensor3) (hE : E.transpose * E = 1)
    (Q : stfSubspace) : IsSTF (E * Q.val * E.transpose) := by
  constructor
  · simp [Matrix.transpose_mul, Q.property.1, Matrix.mul_assoc]
  · calc
      (E * Q.val * E.transpose).trace = (E.transpose * E * Q.val).trace :=
        Matrix.trace_mul_cycle E Q.val E.transpose
      _ = 0 := by simp [hE, Q.property.2]

/-- Rotate an STF tensor from its orthonormal coordinates to physical space. -/
noncomputable def rotatePrintedTensor (E : Tensor3) (hE : E.transpose * E = 1)
    (Q : stfSubspace) : stfSubspace :=
  ⟨E * Q.val * E.transpose, rotated_stf E hE Q⟩

theorem rotated_stf_readout (E : Tensor3) (hE : E.transpose * E = 1)
    (Q : stfSubspace) (v : Vector3) :
    (rotatePrintedTensor E hE Q).val *ᵥ (E *ᵥ v) = E *ᵥ (Q.val *ᵥ v) := by
  have hmatrix : (E * Q.val * E.transpose) * E = E * Q.val := by
    calc
      (E * Q.val * E.transpose) * E = E * Q.val * (E.transpose * E) := by
        simp [Matrix.mul_assoc]
      _ = E * Q.val := by rw [hE, Matrix.mul_one]
  calc
    (rotatePrintedTensor E hE Q).val *ᵥ (E *ᵥ v) =
        ((E * Q.val * E.transpose) * E) *ᵥ v := by
          rw [← Matrix.mulVec_mulVec]
          rfl
    _ = (E * Q.val) *ᵥ v := by rw [hmatrix]
    _ = E *ᵥ (Q.val *ᵥ v) := by rw [Matrix.mulVec_mulVec]

theorem rotated_dotProduct (E : Tensor3) (hE : E.transpose * E = 1)
    (x y : Vector3) :
    (E *ᵥ x) ⬝ᵥ (E *ᵥ y) = x ⬝ᵥ y := by
  calc
    (E *ᵥ x) ⬝ᵥ (E *ᵥ y) =
        x ⬝ᵥ (E.transpose *ᵥ (E *ᵥ y)) := by
          simpa only [dotProduct_comm] using
            (Matrix.dotProduct_transpose_mulVec E x (E *ᵥ y)).symm
    _ = x ⬝ᵥ y := by rw [Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]

theorem rotated_compatibility (E : Tensor3) (hE : E.transpose * E = 1)
    (n m v w : Vector3) :
    twoFullCompatibility (E *ᵥ n) (E *ᵥ m) (E *ᵥ v, E *ᵥ w) =
      twoFullCompatibility n m (v, w) := by
  simp [twoFullCompatibility, rotated_dotProduct E hE]

private theorem rotated_reconstruct (E : Tensor3) (hE : E.transpose * E = 1)
    (v : Vector3) : E *ᵥ (E.transpose *ᵥ v) = v := by
  have hmem : E ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hE
  have hrow : E * E.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem
  rw [Matrix.mulVec_mulVec, hrow, Matrix.one_mulVec]

/-- The displayed inverse returns the prescribed data in every orthogonal
frame whose first two axes place the normals at `e₁` and `c e₁ + s e₂`. -/
theorem printed_inverse_in_orthogonal_frame
    (E : Tensor3) (hE : E.transpose * E = 1)
    (c s : ℝ) (hs : s ≠ 0) (v1 v2 : Vector3)
    (hcompat : twoFullCompatibility (E *ᵥ printedE1)
      (E *ᵥ (c • printedE1 + s • printedE2)) (v1, v2) = 0) :
    let p := E.transpose *ᵥ v1
    let q := E.transpose *ᵥ v2
    let z := printedCoordinateZ c s p q
    twoFullReadout (E *ᵥ printedE1)
      (E *ᵥ (c • printedE1 + s • printedE2))
      (rotatePrintedTensor E hE (printedCoordinateTensor p z)) = (v1, v2) := by
  dsimp
  let p := E.transpose *ᵥ v1
  let q := E.transpose *ᵥ v2
  let b := c • printedE1 + s • printedE2
  let z := printedCoordinateZ c s p q
  have hp : E *ᵥ p = v1 := rotated_reconstruct E hE v1
  have hq : E *ᵥ q = v2 := rotated_reconstruct E hE v2
  have hcoord : twoFullCompatibility printedE1 b (p, q) = 0 := by
    have h := rotated_compatibility E hE printedE1 b p q
    rw [hp, hq] at h
    exact h.symm.trans hcompat
  have hcentral : twoFullReadout printedE1 b (printedCoordinateTensor p z) = (p, q) :=
    printed_coordinate_inverse c s p q hs hcoord
  apply Prod.ext
  · have hfirst := congrArg Prod.fst hcentral
    calc
      (twoFullReadout (E *ᵥ printedE1) (E *ᵥ b)
        (rotatePrintedTensor E hE (printedCoordinateTensor p z))).1 =
          E *ᵥ (twoFullReadout printedE1 b (printedCoordinateTensor p z)).1 := by
            exact rotated_stf_readout E hE (printedCoordinateTensor p z) printedE1
      _ = v1 := by rw [hfirst, hp]
  · have hsecond := congrArg Prod.snd hcentral
    calc
      (twoFullReadout (E *ᵥ printedE1) (E *ᵥ b)
        (rotatePrintedTensor E hE (printedCoordinateTensor p z))).2 =
          E *ᵥ (twoFullReadout printedE1 b (printedCoordinateTensor p z)).2 := by
            exact rotated_stf_readout E hE (printedCoordinateTensor p z) b
      _ = v2 := by rw [hsecond, hq]

theorem printed_coordinate_z_commutes_with_frame (E : Tensor3)
    (c s : ℝ) (v1 v2 : Vector3) :
    printedCoordinateZ c s (E.transpose *ᵥ v1) (E.transpose *ᵥ v2) =
      E.transpose *ᵥ printedCoordinateZ c s v1 v2 := by
  simp [printedCoordinateZ, Matrix.mulVec_sub, Matrix.mulVec_smul]

end Continuance.OrbitalQuadrupole
