import Continuance.OrbitalQuadrupole.TwoFullSensitivity

/-!
# PUB06 Proposition 4.2: canonical five-dimensional information form

The actual two-vector readout has a trace form for any STF tensor. This file
computes that form when the normal Gram matrix is diagonal, using the five
Frobenius-orthonormal STF coordinates printed in the supplement. The resulting
5 × 5 matrix has a 2 × 2 diagonal-tensor block and three scalar blocks. The
change of physical frame for general normals and the complete spectrum proof
remain open.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

def twoFullDiagonalNormalGram (a b : ℝ) : Tensor3 := Matrix.diagonal ![a, b, 0]

theorem two_full_trace_diagonal_coordinates (a b : ℝ) (q : Fin 5 → ℝ) :
    ((stfMatrix q * stfMatrix q) * twoFullDiagonalNormalGram a b).trace =
      a * ((q 0)^2 + (q 2)^2 + (q 3)^2) +
        b * ((q 1)^2 + (q 2)^2 + (q 4)^2) := by
  simp [twoFullDiagonalNormalGram, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
  simp [stfMatrix]
  ring

theorem stf_frobenius_sq_coordinates (q : Fin 5 → ℝ) :
    (stfMatrix q * stfMatrix q).trace =
      (q 0)^2 + (q 1)^2 + (q 0 + q 1)^2 +
        2 * ((q 2)^2 + (q 3)^2 + (q 4)^2) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_three]
  simp [stfMatrix]
  ring

noncomputable def twoFullFrobeniusCoordinates (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![v 0 / Real.sqrt 2 + v 1 / Real.sqrt 6,
    -v 0 / Real.sqrt 2 + v 1 / Real.sqrt 6,
    v 2 / Real.sqrt 2, v 3 / Real.sqrt 2, v 4 / Real.sqrt 2]

theorem two_full_frobenius_coordinates_norm (v : Fin 5 → ℝ) :
    (stfMatrix (twoFullFrobeniusCoordinates v) *
      stfMatrix (twoFullFrobeniusCoordinates v)).trace =
      (v 0)^2 + (v 1)^2 + (v 2)^2 + (v 3)^2 + (v 4)^2 := by
  rw [stf_frobenius_sq_coordinates]
  simp [twoFullFrobeniusCoordinates]
  have h2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6)^2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
  have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hn6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  ring_nf
  rw [h2, h6]
  ring

theorem two_full_diagonal_information_form (a b : ℝ) (v : Fin 5 → ℝ) :
    ((stfMatrix (twoFullFrobeniusCoordinates v) *
      stfMatrix (twoFullFrobeniusCoordinates v)) *
        twoFullDiagonalNormalGram a b).trace =
      (a + b) / 2 * (v 0)^2 + (a - b) / Real.sqrt 3 * (v 0) * (v 1) +
        (a + b) / 6 * (v 1)^2 +
        (a + b) / 2 * (v 2)^2 + a / 2 * (v 3)^2 + b / 2 * (v 4)^2 := by
  rw [two_full_trace_diagonal_coordinates]
  have h2 : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    convert Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (3:ℝ) using 1 <;> norm_num
  have hn2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hn3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [twoFullFrobeniusCoordinates, hs6]
  field_simp
  ring_nf
  rw [h2, h3]
  ring

/-- Information matrix in the normalized STF basis when the normal Gram
matrix is diagonal with entries `a`, `b`, and zero. -/
noncomputable def twoFullDiagonalInformationMatrix (a b : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (a + b) / 2 else
    if i = 0 ∧ j = 1 then (a - b) / (2 * Real.sqrt 3) else
    if i = 1 ∧ j = 0 then (a - b) / (2 * Real.sqrt 3) else
    if i = 1 ∧ j = 1 then (a + b) / 6 else
    if i = 2 ∧ j = 2 then (a + b) / 2 else
    if i = 3 ∧ j = 3 then a / 2 else
    if i = 4 ∧ j = 4 then b / 2 else 0

theorem two_full_diagonal_information_matrix_form (a b : ℝ) (v : Fin 5 → ℝ) :
    v ⬝ᵥ (twoFullDiagonalInformationMatrix a b *ᵥ v) =
      ((stfMatrix (twoFullFrobeniusCoordinates v) *
        stfMatrix (twoFullFrobeniusCoordinates v)) *
        twoFullDiagonalNormalGram a b).trace := by
  rw [two_full_diagonal_information_form]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    twoFullDiagonalInformationMatrix]
  ring

theorem two_full_diagonal_information_actual_readout
    (n m : Vector3) (a b : ℝ)
    (hB : twoFullNormalGram n m = twoFullDiagonalNormalGram a b)
    (v : Fin 5 → ℝ) :
    v ⬝ᵥ (twoFullDiagonalInformationMatrix a b *ᵥ v) =
      twoFullReadingNormSquared n m
        ⟨stfMatrix (twoFullFrobeniusCoordinates v),
          stf_matrix_is_stf _⟩ := by
  rw [two_full_reading_norm_trace, hB]
  exact two_full_diagonal_information_matrix_form a b v

theorem two_full_diagonal_information_offdiag_eigenvectors (a b : ℝ) :
    twoFullDiagonalInformationMatrix a b *ᵥ ![(0:ℝ), 0, 1, 0, 0] =
      ((a + b) / 2) • ![(0:ℝ), 0, 1, 0, 0] ∧
    twoFullDiagonalInformationMatrix a b *ᵥ ![(0:ℝ), 0, 0, 1, 0] =
      (a / 2) • ![(0:ℝ), 0, 0, 1, 0] ∧
    twoFullDiagonalInformationMatrix a b *ᵥ ![(0:ℝ), 0, 0, 0, 1] =
      (b / 2) • ![(0:ℝ), 0, 0, 0, 1] := by
  constructor
  · ext i
    fin_cases i <;>
      simp [twoFullDiagonalInformationMatrix, Matrix.mulVec,
        vecHead, vecTail]

  constructor
  · ext i
    fin_cases i <;>
      simp [twoFullDiagonalInformationMatrix, Matrix.mulVec,
        vecHead, vecTail]
  · ext i
    fin_cases i <;>
      simp [twoFullDiagonalInformationMatrix, Matrix.mulVec,
        vecHead, vecTail]

/-- Both printed diagonal-block eigenvalues satisfy its characteristic
equation after the normal Gram eigenvalues become `1+c` and `1-c`. -/
theorem two_full_diagonal_block_characteristic (c : ℝ) :
    let r := Real.sqrt (1 + 3 * c^2)
    let upper := (2 + r) / 3
    let lower := (2 - r) / 3
    (1 - upper) * (1 / 3 - upper) - c^2 / 3 = 0 ∧
    (1 - lower) * (1 / 3 - lower) - c^2 / 3 = 0 := by
  dsimp
  have hs : (Real.sqrt (1 + 3 * c^2))^2 = 1 + 3 * c^2 := by
    apply Real.sq_sqrt
    positivity
  constructor <;> nlinarith

end Continuance.OrbitalQuadrupole
