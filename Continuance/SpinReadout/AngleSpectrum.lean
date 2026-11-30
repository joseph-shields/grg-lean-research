import Continuance.SpinReadout.ScalarLowerBound

/-!
# PUB05 Proposition 6.1: common-angle symmetric-sector spectrum

The source works on symmetric correlation matrices, with Frobenius
input norm and unweighted Euclidean norm on three oriented-correlation
contrast vectors. The first result below derives its exact quadratic
form from the actual Rodrigues rotations.
-/

namespace Continuance.SpinReadout

/-- Squared output norm of the three equal-angle axis contrasts. -/
noncomputable def commonAngleContrastSq (θ : ℝ) (S : Correlation3) : ℝ :=
  squaredLength3 (orientedCorrelation (rotationAbout θ axisX * S)) +
  squaredLength3 (orientedCorrelation (rotationAbout θ axisY * S)) +
  squaredLength3 (orientedCorrelation (rotationAbout θ axisZ * S))

/-- Formula (6.2) of the frozen manuscript, in its six independent
symmetric matrix coordinates. -/
theorem common_angle_norm_formula
    (θ x y z u v w : ℝ) :
    commonAngleContrastSq θ (symmetricCorrelation x y z u v w) =
      (1 - Real.cos θ) * (y ^ 2 + u ^ 2 + v ^ 2) +
      (Real.sin θ) ^ 2 / 4 *
        ((x + z + w) ^ 2 + x ^ 2 + z ^ 2 + w ^ 2) := by
  have hx : squaredLength3 axisX = 1 := by
    norm_num [squaredLength3, axisX, Fin.sum_univ_three]
  have hy : squaredLength3 axisY = 1 := by
    norm_num [squaredLength3, axisY, Fin.sum_univ_three]
  have hz : squaredLength3 axisZ = 1 := by
    norm_num [squaredLength3, axisZ, Fin.sum_univ_three]
  have hs := symmetric_correlation_transpose x y z u v w
  unfold commonAngleContrastSq
  rw [angle_resolved_norm θ axisX _ hx hs,
    angle_resolved_norm θ axisY _ hy hs,
    angle_resolved_norm θ axisZ _ hz hs]
  simp only [symmetric_trace_eq_matrix_trace]
  simp [symmetricCorrelation, axisX, axisY, axisZ,
    axisProjection, Matrix.mulVec, dotProduct, dot3,
    symmetricTrace, squaredLength3, Fin.sum_univ_three]
  ring

/-- Six coordinates in the source's `(x,y,z,u,v,w)` order. -/
def angleSymmetricFromSix (q : Fin 6 → ℝ) : Correlation3 :=
  symmetricCorrelation (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)

theorem angle_symmetric_from_six_add (p q : Fin 6 → ℝ) :
    angleSymmetricFromSix (p + q) =
      angleSymmetricFromSix p + angleSymmetricFromSix q := by
  ext i j
  change angleSymmetricFromSix (p + q) i j =
    angleSymmetricFromSix p i j + angleSymmetricFromSix q i j
  fin_cases i <;> fin_cases j <;>
    simp [angleSymmetricFromSix, symmetricCorrelation]

/-- The actual nine oriented-correlation contrasts in source order. -/
noncomputable def commonAngleContrasts (θ : ℝ) (q : Fin 6 → ℝ) :
    Fin 3 → Bloch3 :=
  let S := angleSymmetricFromSix q
  ![orientedCorrelation (rotationAbout θ axisX * S),
    orientedCorrelation (rotationAbout θ axisY * S),
    orientedCorrelation (rotationAbout θ axisZ * S)]

theorem common_angle_contrasts_add (θ : ℝ) (p q : Fin 6 → ℝ) :
    commonAngleContrasts θ (p + q) =
      commonAngleContrasts θ p + commonAngleContrasts θ q := by
  funext k i
  fin_cases k <;>
    simp [commonAngleContrasts, angle_symmetric_from_six_add,
      Matrix.mul_add, oriented_correlation_add]

/-- Unweighted Euclidean output pairing for the nine contrasts. -/
noncomputable def commonAngleOutputInner
    (θ : ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3,
    commonAngleContrasts θ p k i * commonAngleContrasts θ q k i

theorem common_angle_output_inner_self (θ : ℝ) (q : Fin 6 → ℝ) :
    commonAngleOutputInner θ q q =
      commonAngleContrastSq θ (angleSymmetricFromSix q) := by
  simp [commonAngleOutputInner, commonAngleContrasts,
    commonAngleContrastSq, squaredLength3, Fin.sum_univ_three]
  ring

theorem common_angle_output_inner_symm (θ : ℝ) (p q : Fin 6 → ℝ) :
    commonAngleOutputInner θ p q = commonAngleOutputInner θ q p := by
  simp only [commonAngleOutputInner]
  congr 1
  funext k
  congr 1
  funext i
  ring

theorem common_angle_output_inner_add_self (θ : ℝ)
    (p q : Fin 6 → ℝ) :
    commonAngleOutputInner θ (p + q) (p + q) =
      commonAngleOutputInner θ p p +
        2 * commonAngleOutputInner θ p q +
        commonAngleOutputInner θ q q := by
  simp [commonAngleOutputInner, common_angle_contrasts_add,
    Fin.sum_univ_succ]
  ring

/-- The Frobenius inner product on symmetric matrices, transported
to the six independent coordinates. Off-diagonal entries occur twice. -/
def symmetricFrobeniusInner (p q : Fin 6 → ℝ) : ℝ :=
  p 0 * q 0 + p 2 * q 2 + p 5 * q 5 +
    2 * (p 1 * q 1 + p 3 * q 3 + p 4 * q 4)

theorem symmetric_frobenius_inner_eq_matrix_sum
    (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p q =
      ∑ i : Fin 3, ∑ j : Fin 3,
        angleSymmetricFromSix p i j * angleSymmetricFromSix q i j := by
  simp [symmetricFrobeniusInner, angleSymmetricFromSix,
    symmetricCorrelation, Fin.sum_univ_three]
  ring

theorem symmetric_frobenius_inner_symm (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p q = symmetricFrobeniusInner q p := by
  simp [symmetricFrobeniusInner]
  ring

theorem symmetric_frobenius_inner_add_left
    (p q r : Fin 6 → ℝ) :
    symmetricFrobeniusInner (p + q) r =
      symmetricFrobeniusInner p r + symmetricFrobeniusInner q r := by
  simp [symmetricFrobeniusInner]
  ring

theorem symmetric_frobenius_inner_add_right
    (p q r : Fin 6 → ℝ) :
    symmetricFrobeniusInner p (q + r) =
      symmetricFrobeniusInner p q + symmetricFrobeniusInner p r := by
  simp [symmetricFrobeniusInner]
  ring

/-- The Gram operator for the three-axis contrast map in the source's
Frobenius geometry. -/
noncomputable def commonAngleGram (θ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let d := (Real.sin θ) ^ 2 / 4
  let h := (1 - Real.cos θ) / 2
  !![2*d, 0, d, 0, 0, d;
    0, h, 0, 0, 0, 0;
    d, 0, 2*d, 0, 0, d;
    0, 0, 0, h, 0, 0;
    0, 0, 0, 0, h, 0;
    d, 0, d, 0, 0, 2*d]

theorem common_angle_gram_quadratic (θ : ℝ) (q : Fin 6 → ℝ) :
    symmetricFrobeniusInner q ((commonAngleGram θ).mulVec q) =
      commonAngleContrastSq θ (angleSymmetricFromSix q) := by
  rw [show angleSymmetricFromSix q =
      symmetricCorrelation (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) from rfl,
    common_angle_norm_formula]
  simp [symmetricFrobeniusInner, commonAngleGram,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem common_angle_gram_inner_symm (θ : ℝ) (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p ((commonAngleGram θ).mulVec q) =
      symmetricFrobeniusInner q ((commonAngleGram θ).mulVec p) := by
  simp [symmetricFrobeniusInner, commonAngleGram,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem common_angle_gram_inner_add_self (θ : ℝ)
    (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner (p + q)
      ((commonAngleGram θ).mulVec (p + q)) =
      symmetricFrobeniusInner p ((commonAngleGram θ).mulVec p) +
        2 * symmetricFrobeniusInner p ((commonAngleGram θ).mulVec q) +
        symmetricFrobeniusInner q ((commonAngleGram θ).mulVec q) := by
  rw [Matrix.mulVec_add, symmetric_frobenius_inner_add_left,
    symmetric_frobenius_inner_add_right,
    symmetric_frobenius_inner_add_right]
  rw [common_angle_gram_inner_symm θ q p]
  ring

/-- The diagonalized matrix is exactly `L*L` for the source's
unweighted nine-output pairing and Frobenius input pairing. This
bilinear identity, rather than only a norm equality, identifies the
adjoint Gram operator. -/
theorem common_angle_gram_is_contrast_gram
    (θ : ℝ) (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p ((commonAngleGram θ).mulVec q) =
      commonAngleOutputInner θ p q := by
  have hsum : symmetricFrobeniusInner (p + q)
      ((commonAngleGram θ).mulVec (p + q)) =
      commonAngleOutputInner θ (p + q) (p + q) := by
    rw [common_angle_gram_quadratic, common_angle_output_inner_self]
  have hp : symmetricFrobeniusInner p ((commonAngleGram θ).mulVec p) =
      commonAngleOutputInner θ p p := by
    rw [common_angle_gram_quadratic, common_angle_output_inner_self]
  have hq : symmetricFrobeniusInner q ((commonAngleGram θ).mulVec q) =
      commonAngleOutputInner θ q q := by
    rw [common_angle_gram_quadratic, common_angle_output_inner_self]
  rw [common_angle_gram_inner_add_self,
    common_angle_output_inner_add_self] at hsum
  linarith

/-- Fixed eigenframe: two diagonal trace-free directions, three
off-diagonal directions, and the scalar matrix. -/
def commonAngleEigenframeQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 1, 0, 0, 0, 1;
    0, 0, 1, 0, 0, 0;
    -1, 1, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    0, -2, 0, 0, 0, 1]

def commonAngleEigenframeInverseQ : Matrix (Fin 6) (Fin 6) ℚ :=
  !![(1/2 : ℚ), 0, -1/2, 0, 0, 0;
    1/6, 0, 1/6, 0, 0, -1/3;
    0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0;
    1/3, 0, 1/3, 0, 0, 1/3]

theorem common_angle_eigenframe_inverse_left :
    commonAngleEigenframeInverseQ * commonAngleEigenframeQ = 1 := by
  decide +kernel

theorem common_angle_eigenframe_inverse_right :
    commonAngleEigenframeQ * commonAngleEigenframeInverseQ = 1 := by
  decide +kernel

def commonAngleEigenframe : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (commonAngleEigenframeQ i j : ℝ)

def commonAngleEigenframeInverse : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (commonAngleEigenframeInverseQ i j : ℝ)

theorem common_angle_eigenframe_inverse_real_left :
    commonAngleEigenframeInverse * commonAngleEigenframe = 1 := by
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ =>
    M.map (Rat.castHom ℝ)) common_angle_eigenframe_inverse_left
  rw [Matrix.map_mul] at h
  have hQ : commonAngleEigenframeQ.map (Rat.castHom ℝ) =
      commonAngleEigenframe := by ext i j; rfl
  have hK : commonAngleEigenframeInverseQ.map (Rat.castHom ℝ) =
      commonAngleEigenframeInverse := by ext i j; rfl
  rw [hK, hQ] at h
  simpa using h

theorem common_angle_eigenframe_inverse_real_right :
    commonAngleEigenframe * commonAngleEigenframeInverse = 1 := by
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ =>
    M.map (Rat.castHom ℝ)) common_angle_eigenframe_inverse_right
  rw [Matrix.map_mul] at h
  have hQ : commonAngleEigenframeQ.map (Rat.castHom ℝ) =
      commonAngleEigenframe := by ext i j; rfl
  have hK : commonAngleEigenframeInverseQ.map (Rat.castHom ℝ) =
      commonAngleEigenframeInverse := by ext i j; rfl
  rw [hQ, hK] at h
  simpa using h

noncomputable def commonAngleEigenvalues (θ : ℝ) : Fin 6 → ℝ :=
  let d := (Real.sin θ) ^ 2 / 4
  let h := (1 - Real.cos θ) / 2
  ![d, d, h, h, h, (Real.sin θ) ^ 2]

theorem common_angle_gram_diagonalizes (θ : ℝ) :
    commonAngleGram θ * commonAngleEigenframe =
      commonAngleEigenframe * Matrix.diagonal (commonAngleEigenvalues θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commonAngleGram, commonAngleEigenframe,
      commonAngleEigenframeQ, commonAngleEigenvalues,
      Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ] <;>
    ring

/-- The diagonalization columns are visibly two trace-free diagonal,
three symmetric off-diagonal, and one scalar direction. The inverse
frame theorem proves that these six directions span the whole sector. -/
theorem common_angle_eigenframe_columns :
    commonAngleEigenframe.col 0 = ![1, 0, -1, 0, 0, 0] ∧
    commonAngleEigenframe.col 1 = ![1, 0, 1, 0, 0, -2] ∧
    commonAngleEigenframe.col 2 = ![0, 1, 0, 0, 0, 0] ∧
    commonAngleEigenframe.col 3 = ![0, 0, 0, 1, 0, 0] ∧
    commonAngleEigenframe.col 4 = ![0, 0, 0, 0, 1, 0] ∧
    commonAngleEigenframe.col 5 = ![1, 0, 1, 0, 0, 1] := by
  constructor
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]
  constructor
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]
  constructor
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]
  constructor
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]
  constructor
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]
  · funext i; fin_cases i <;>
      norm_num [commonAngleEigenframe, commonAngleEigenframeQ, Matrix.col]

theorem common_angle_eigenframe_frobenius_orthogonal
    (i j : Fin 6) (hij : i ≠ j) :
    symmetricFrobeniusInner (commonAngleEigenframe.col i)
      (commonAngleEigenframe.col j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [symmetricFrobeniusInner, commonAngleEigenframe,
      commonAngleEigenframeQ, Matrix.col] <;> norm_num

theorem common_angle_gram_factorization (θ : ℝ) :
    commonAngleGram θ =
      commonAngleEigenframe * Matrix.diagonal (commonAngleEigenvalues θ) *
        commonAngleEigenframeInverse := by
  calc
    commonAngleGram θ = commonAngleGram θ * 1 := by rw [mul_one]
    _ = commonAngleGram θ *
          (commonAngleEigenframe * commonAngleEigenframeInverse) := by
            rw [common_angle_eigenframe_inverse_real_right]
    _ = (commonAngleGram θ * commonAngleEigenframe) *
          commonAngleEigenframeInverse := by rw [Matrix.mul_assoc]
    _ = _ := by rw [common_angle_gram_diagonalizes]

/-- The exact characteristic polynomial records the three source
eigenvalues with algebraic multiplicities two, three and one. -/
theorem common_angle_gram_charpoly (θ : ℝ) :
    (commonAngleGram θ).charpoly =
      (Polynomial.X - Polynomial.C ((Real.sin θ) ^ 2 / 4)) ^ 2 *
      (Polynomial.X - Polynomial.C ((1 - Real.cos θ) / 2)) ^ 3 *
      (Polynomial.X - Polynomial.C ((Real.sin θ) ^ 2)) := by
  let Q := commonAngleEigenframe
  let K := commonAngleEigenframeInverse
  let D := Matrix.diagonal (commonAngleEigenvalues θ)
  have hKQ : K * Q = 1 := common_angle_eigenframe_inverse_real_left
  calc
    (commonAngleGram θ).charpoly = ((Q * D) * K).charpoly := by
      rw [common_angle_gram_factorization]
    _ = (K * (Q * D)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = D.charpoly := by rw [← Matrix.mul_assoc, hKQ, one_mul]
    _ = ∏ j : Fin 6, (Polynomial.X - Polynomial.C (commonAngleEigenvalues θ j)) :=
      Matrix.charpoly_diagonal _
    _ = _ := by
      simp [Fin.prod_univ_succ, commonAngleEigenvalues]
      ring

end Continuance.SpinReadout
