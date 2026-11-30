import Continuance.SpinReadout.AngleSpectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# PUB05 Corollary 6.2: weakest sensitivity for orthogonal axes

The design class is three rotations about the fixed mutually orthogonal
coordinate axes, with a potentially different angle on each axis. Input
and output norms are the same Frobenius and unweighted contrast norms
used in Proposition 6.1.
-/

namespace Continuance.SpinReadout

/-- The squared norm of the source contrast map with independent
angles on the three fixed orthogonal axes. -/
noncomputable def orthogonalAxisContrastSq
    (angles : Fin 3 → ℝ) (S : Correlation3) : ℝ :=
  squaredLength3 (orientedCorrelation (rotationAbout (angles 0) axisX * S)) +
  squaredLength3 (orientedCorrelation (rotationAbout (angles 1) axisY * S)) +
  squaredLength3 (orientedCorrelation (rotationAbout (angles 2) axisZ * S))

theorem orthogonal_axis_common_angle (θ : ℝ) (S : Correlation3) :
    orthogonalAxisContrastSq (fun _ => θ) S = commonAngleContrastSq θ S := rfl

/-- Every diagonal trace-free symmetric remainder is parameterized
by two real numbers. -/
def diagonalTraceFree (x z : ℝ) : Correlation3 :=
  symmetricCorrelation x 0 z 0 0 (-x - z)

theorem diagonal_trace_free_symmetric (x z : ℝ) :
    (diagonalTraceFree x z).transpose = diagonalTraceFree x z :=
  symmetric_correlation_transpose _ _ _ _ _ _

theorem diagonal_trace_free_trace (x z : ℝ) :
    (diagonalTraceFree x z).trace = 0 := by
  simp [diagonalTraceFree, symmetric_trace_eq_matrix_trace,
    symmetricTrace]

/-- The source's arbitrary-angle calculation on the entire diagonal
trace-free plane. -/
theorem orthogonal_axis_diagonal_trace_free_formula
    (angles : Fin 3 → ℝ) (x z : ℝ) :
    orthogonalAxisContrastSq angles (diagonalTraceFree x z) =
      (Real.sin (angles 0)) ^ 2 / 4 * x ^ 2 +
      (Real.sin (angles 1)) ^ 2 / 4 * z ^ 2 +
      (Real.sin (angles 2)) ^ 2 / 4 * (-x - z) ^ 2 := by
  have hx : squaredLength3 axisX = 1 := by
    norm_num [squaredLength3, axisX, Fin.sum_univ_three]
  have hy : squaredLength3 axisY = 1 := by
    norm_num [squaredLength3, axisY, Fin.sum_univ_three]
  have hz : squaredLength3 axisZ = 1 := by
    norm_num [squaredLength3, axisZ, Fin.sum_univ_three]
  have hs := diagonal_trace_free_symmetric x z
  unfold orthogonalAxisContrastSq
  rw [angle_resolved_norm (angles 0) axisX _ hx hs,
    angle_resolved_norm (angles 1) axisY _ hy hs,
    angle_resolved_norm (angles 2) axisZ _ hz hs]
  rw [diagonal_trace_free_trace]
  simp [diagonalTraceFree, symmetricCorrelation, axisX, axisY, axisZ,
    axisProjection, Matrix.mulVec, dotProduct, dot3,
    squaredLength3, Fin.sum_univ_three]
  left
  ring

/-- The full six-coordinate quadratic form when the three fixed
orthogonal axes have different rotation angles. -/
theorem orthogonal_axis_norm_formula
    (angles : Fin 3 → ℝ) (x y z u v w : ℝ) :
    orthogonalAxisContrastSq angles (symmetricCorrelation x y z u v w) =
      (1 - Real.cos (angles 0)) / 2 * (y ^ 2 + u ^ 2) +
      (Real.sin (angles 0)) ^ 2 / 4 * (z + w) ^ 2 +
      (1 - Real.cos (angles 1)) / 2 * (y ^ 2 + v ^ 2) +
      (Real.sin (angles 1)) ^ 2 / 4 * (x + w) ^ 2 +
      (1 - Real.cos (angles 2)) / 2 * (u ^ 2 + v ^ 2) +
      (Real.sin (angles 2)) ^ 2 / 4 * (x + z) ^ 2 := by
  have hx : squaredLength3 axisX = 1 := by
    norm_num [squaredLength3, axisX, Fin.sum_univ_three]
  have hy : squaredLength3 axisY = 1 := by
    norm_num [squaredLength3, axisY, Fin.sum_univ_three]
  have hz : squaredLength3 axisZ = 1 := by
    norm_num [squaredLength3, axisZ, Fin.sum_univ_three]
  have hs := symmetric_correlation_transpose x y z u v w
  unfold orthogonalAxisContrastSq
  rw [angle_resolved_norm (angles 0) axisX _ hx hs,
    angle_resolved_norm (angles 1) axisY _ hy hs,
    angle_resolved_norm (angles 2) axisZ _ hz hs]
  simp only [symmetric_trace_eq_matrix_trace]
  simp [symmetricCorrelation, axisX, axisY, axisZ, symmetricTrace,
    axisProjection, Matrix.mulVec, dotProduct, dot3,
    squaredLength3, Fin.sum_univ_three]
  ring

/-- The six-dimensional Gram operator for arbitrary axis-specific
angles, in the source's Frobenius geometry. -/
noncomputable def orthogonalAxisGram
    (angles : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let d₀ := (Real.sin (angles 0)) ^ 2 / 4
  let d₁ := (Real.sin (angles 1)) ^ 2 / 4
  let d₂ := (Real.sin (angles 2)) ^ 2 / 4
  let h₀ := (1 - Real.cos (angles 0)) / 2
  let h₁ := (1 - Real.cos (angles 1)) / 2
  let h₂ := (1 - Real.cos (angles 2)) / 2
  !![d₁+d₂, 0, d₂, 0, 0, d₁;
    0, (h₀+h₁)/2, 0, 0, 0, 0;
    d₂, 0, d₀+d₂, 0, 0, d₀;
    0, 0, 0, (h₀+h₂)/2, 0, 0;
    0, 0, 0, 0, (h₁+h₂)/2, 0;
    d₁, 0, d₀, 0, 0, d₀+d₁]

theorem orthogonal_axis_gram_symmetric (angles : Fin 3 → ℝ) :
    (orthogonalAxisGram angles).transpose = orthogonalAxisGram angles := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthogonalAxisGram]

theorem orthogonal_axis_gram_isHermitian (angles : Fin 3 → ℝ) :
    (orthogonalAxisGram angles).IsHermitian := by
  change (orthogonalAxisGram angles).conjTranspose = orthogonalAxisGram angles
  ext i j
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M j i)
    (orthogonal_axis_gram_symmetric angles)
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h.symm

theorem orthogonal_axis_gram_quadratic
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) :
    symmetricFrobeniusInner q ((orthogonalAxisGram angles).mulVec q) =
      orthogonalAxisContrastSq angles (angleSymmetricFromSix q) := by
  rw [show angleSymmetricFromSix q =
      symmetricCorrelation (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) from rfl,
    orthogonal_axis_norm_formula]
  simp [symmetricFrobeniusInner, orthogonalAxisGram,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

noncomputable def orthogonalAxisContrasts
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) : Fin 3 → Bloch3 :=
  let S := angleSymmetricFromSix q
  ![orientedCorrelation (rotationAbout (angles 0) axisX * S),
    orientedCorrelation (rotationAbout (angles 1) axisY * S),
    orientedCorrelation (rotationAbout (angles 2) axisZ * S)]

theorem orthogonal_axis_contrasts_add
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) :
    orthogonalAxisContrasts angles (p + q) =
      orthogonalAxisContrasts angles p + orthogonalAxisContrasts angles q := by
  funext k i
  fin_cases k <;>
    simp [orthogonalAxisContrasts, angle_symmetric_from_six_add,
      Matrix.mul_add, oriented_correlation_add]

noncomputable def orthogonalAxisOutputInner
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3,
    orthogonalAxisContrasts angles p k i *
      orthogonalAxisContrasts angles q k i

theorem orthogonal_axis_output_inner_self
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) :
    orthogonalAxisOutputInner angles q q =
      orthogonalAxisContrastSq angles (angleSymmetricFromSix q) := by
  simp [orthogonalAxisOutputInner, orthogonalAxisContrasts,
    orthogonalAxisContrastSq, squaredLength3, Fin.sum_univ_three]
  ring

theorem orthogonal_axis_output_inner_add_self
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) :
    orthogonalAxisOutputInner angles (p + q) (p + q) =
      orthogonalAxisOutputInner angles p p +
        2 * orthogonalAxisOutputInner angles p q +
        orthogonalAxisOutputInner angles q q := by
  simp [orthogonalAxisOutputInner, orthogonal_axis_contrasts_add,
    Fin.sum_univ_succ]
  ring

theorem orthogonal_axis_gram_inner_symm
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p ((orthogonalAxisGram angles).mulVec q) =
      symmetricFrobeniusInner q ((orthogonalAxisGram angles).mulVec p) := by
  simp [symmetricFrobeniusInner, orthogonalAxisGram,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem orthogonal_axis_gram_inner_add_self
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner (p + q)
      ((orthogonalAxisGram angles).mulVec (p + q)) =
      symmetricFrobeniusInner p ((orthogonalAxisGram angles).mulVec p) +
        2 * symmetricFrobeniusInner p ((orthogonalAxisGram angles).mulVec q) +
        symmetricFrobeniusInner q ((orthogonalAxisGram angles).mulVec q) := by
  rw [Matrix.mulVec_add, symmetric_frobenius_inner_add_left,
    symmetric_frobenius_inner_add_right,
    symmetric_frobenius_inner_add_right]
  rw [orthogonal_axis_gram_inner_symm angles q p]
  ring

/-- Full source-model adjoint Gram identity, including arbitrary
different angles on the three fixed mutually orthogonal axes. -/
theorem orthogonal_axis_gram_is_contrast_gram
    (angles : Fin 3 → ℝ) (p q : Fin 6 → ℝ) :
    symmetricFrobeniusInner p ((orthogonalAxisGram angles).mulVec q) =
      orthogonalAxisOutputInner angles p q := by
  have hsum : symmetricFrobeniusInner (p + q)
      ((orthogonalAxisGram angles).mulVec (p + q)) =
      orthogonalAxisOutputInner angles (p + q) (p + q) := by
    rw [orthogonal_axis_gram_quadratic,
      orthogonal_axis_output_inner_self]
  have hp : symmetricFrobeniusInner p
      ((orthogonalAxisGram angles).mulVec p) =
      orthogonalAxisOutputInner angles p p := by
    rw [orthogonal_axis_gram_quadratic,
      orthogonal_axis_output_inner_self]
  have hq : symmetricFrobeniusInner q
      ((orthogonalAxisGram angles).mulVec q) =
      orthogonalAxisOutputInner angles q q := by
    rw [orthogonal_axis_gram_quadratic,
      orthogonal_axis_output_inner_self]
  rw [orthogonal_axis_gram_inner_add_self,
    orthogonal_axis_output_inner_add_self] at hsum
  linarith

theorem orthogonal_axis_gram_common_angle (θ : ℝ) :
    orthogonalAxisGram (fun _ => θ) = commonAngleGram θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthogonalAxisGram, commonAngleGram] <;> ring

theorem orthogonal_axis_euclidean_quadratic_formula
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) :
    (∑ i : Fin 6, q i * (orthogonalAxisGram angles).mulVec q i) =
      (Real.sin (angles 0)) ^ 2 / 4 * (q 2 + q 5) ^ 2 +
      (Real.sin (angles 1)) ^ 2 / 4 * (q 0 + q 5) ^ 2 +
      (Real.sin (angles 2)) ^ 2 / 4 * (q 0 + q 2) ^ 2 +
      (1 - Real.cos (angles 0) + (1 - Real.cos (angles 1))) / 4 * (q 1) ^ 2 +
      (1 - Real.cos (angles 0) + (1 - Real.cos (angles 2))) / 4 * (q 3) ^ 2 +
      (1 - Real.cos (angles 1) + (1 - Real.cos (angles 2))) / 4 * (q 4) ^ 2 := by
  simp [orthogonalAxisGram, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem orthogonal_axis_euclidean_quadratic_nonneg
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) :
    0 ≤ ∑ i : Fin 6, q i * (orthogonalAxisGram angles).mulVec q i := by
  rw [orthogonal_axis_euclidean_quadratic_formula]
  have h0 := Real.cos_le_one (angles 0)
  have h1 := Real.cos_le_one (angles 1)
  have h2 := Real.cos_le_one (angles 2)
  positivity

theorem common_angle_euclidean_gap_identity (θ : ℝ) (q : Fin 6 → ℝ) :
    (∑ i : Fin 6,
      q i * (orthogonalAxisGram (fun _ => θ)).mulVec q i) -
      (Real.sin θ) ^ 2 / 4 * (∑ i : Fin 6, (q i) ^ 2) =
      (Real.sin θ) ^ 2 / 4 * (q 0 + q 2 + q 5) ^ 2 +
      (1 - Real.cos θ) ^ 2 / 4 *
        ((q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2) := by
  rw [orthogonal_axis_euclidean_quadratic_formula]
  have htrig : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [htrig]
  simp [Fin.sum_univ_succ]
  ring

theorem common_angle_euclidean_quadratic_lower
    (θ : ℝ) (q : Fin 6 → ℝ) :
    (Real.sin θ) ^ 2 / 4 * (∑ i : Fin 6, (q i) ^ 2) ≤
      ∑ i : Fin 6,
        q i * (orthogonalAxisGram (fun _ => θ)).mulVec q i := by
  have h := common_angle_euclidean_gap_identity θ q
  have hfirst : 0 ≤ (Real.sin θ) ^ 2 / 4 *
      (q 0 + q 2 + q 5) ^ 2 := by positivity
  have hsecond : 0 ≤ (1 - Real.cos θ) ^ 2 / 4 *
      ((q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2) := by positivity
  linarith

/-- The Frobenius square for the diagonal trace-free family. -/
theorem diagonal_trace_free_frobenius_sq (x z : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      (diagonalTraceFree x z i j) ^ 2) =
      x ^ 2 + z ^ 2 + (-x - z) ^ 2 := by
  simp [diagonalTraceFree, symmetricCorrelation, Fin.sum_univ_three]

theorem orthogonal_axis_diagonal_trace_free_bound
    (angles : Fin 3 → ℝ) (x z : ℝ) :
    orthogonalAxisContrastSq angles (diagonalTraceFree x z) ≤
      (1 / 4 : ℝ) *
        (∑ i : Fin 3, ∑ j : Fin 3,
          (diagonalTraceFree x z i j) ^ 2) := by
  rw [orthogonal_axis_diagonal_trace_free_formula,
    diagonal_trace_free_frobenius_sq]
  have hx : (Real.sin (angles 0)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (angles 0),
      sq_nonneg (Real.cos (angles 0))]
  have hy : (Real.sin (angles 1)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (angles 1),
      sq_nonneg (Real.cos (angles 1))]
  have hz : (Real.sin (angles 2)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (angles 2),
      sq_nonneg (Real.cos (angles 2))]
  have hxx := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg x)
  have hzz := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg z)
  have hww := mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (-x - z))
  nlinarith

/-- One fixed nonzero diagonal trace-free remainder witnesses the
uniform one-quarter upper bound for every triple of angles. -/
theorem orthogonal_axis_one_quarter_witness (angles : Fin 3 → ℝ) :
    ∃ S : Correlation3,
      S.transpose = S ∧ S ≠ 0 ∧
      orthogonalAxisContrastSq angles S ≤
        (1 / 4 : ℝ) *
          (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) := by
  refine ⟨diagonalTraceFree 1 (-1),
    diagonal_trace_free_symmetric 1 (-1), ?_,
    orthogonal_axis_diagonal_trace_free_bound angles 1 (-1)⟩
  intro h
  have h00 := congrArg (fun M : Correlation3 => M 0 0) h
  norm_num [diagonalTraceFree, symmetricCorrelation] at h00

/-- The sum of the three squared contrast vectors is nonnegative
for every real input and every angle triple. -/
theorem orthogonal_axis_contrast_nonneg
    (angles : Fin 3 → ℝ) (S : Correlation3) :
    0 ≤ orthogonalAxisContrastSq angles S := by
  have hsq (v : Bloch3) : 0 ≤ squaredLength3 v := by
    exact Finset.sum_nonneg (by intro i hi; exact sq_nonneg _)
  unfold orthogonalAxisContrastSq
  exact add_nonneg
    (add_nonneg (hsq _) (hsq _)) (hsq _)

/-- The Frobenius square is positive for every nonzero six-coordinate
input; this is the denominator of the Rayleigh quotient. -/
theorem symmetric_frobenius_sq_pos
    (q : Fin 6 → ℝ) (hq : q ≠ 0) :
    0 < symmetricFrobeniusInner q q := by
  by_contra h
  have hle : symmetricFrobeniusInner q q ≤ 0 := le_of_not_gt h
  have h0 : q 0 = 0 := by
    have hsum : 0 ≤ (q 2) ^ 2 + (q 5) ^ 2 +
      2 * ((q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2) := by positivity
    have hsq := sq_nonneg (q 0)
    have : (q 0) ^ 2 = 0 := by
      unfold symmetricFrobeniusInner at hle
      nlinarith
    nlinarith
  have h1 : q 1 = 0 := by
    unfold symmetricFrobeniusInner at hle
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 2), sq_nonneg (q 5),
      sq_nonneg (q 3), sq_nonneg (q 4)]
  have h2 : q 2 = 0 := by
    unfold symmetricFrobeniusInner at hle
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 5),
      sq_nonneg (q 3), sq_nonneg (q 4)]
  have h3 : q 3 = 0 := by
    unfold symmetricFrobeniusInner at hle
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2),
      sq_nonneg (q 5), sq_nonneg (q 4)]
  have h4 : q 4 = 0 := by
    unfold symmetricFrobeniusInner at hle
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2),
      sq_nonneg (q 5), sq_nonneg (q 3)]
  have h5 : q 5 = 0 := by
    unfold symmetricFrobeniusInner at hle
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2),
      sq_nonneg (q 3), sq_nonneg (q 4)]
  apply hq
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

/-- Every common-angle input has at least the diagonal trace-free
Rayleigh coefficient. The gap is a sum of explicit nonnegative
off-diagonal and trace terms. -/
theorem common_angle_gap_identity (θ : ℝ) (q : Fin 6 → ℝ) :
    commonAngleContrastSq θ (angleSymmetricFromSix q) -
      (Real.sin θ) ^ 2 / 4 * symmetricFrobeniusInner q q =
      (1 - Real.cos θ) ^ 2 / 2 *
        ((q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2) +
      (Real.sin θ) ^ 2 / 4 * (q 0 + q 2 + q 5) ^ 2 := by
  rw [show angleSymmetricFromSix q =
      symmetricCorrelation (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) from rfl,
    common_angle_norm_formula]
  have htrig : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [htrig]
  simp [symmetricFrobeniusInner]
  ring

theorem common_angle_weakest_lower_bound (θ : ℝ) (q : Fin 6 → ℝ) :
    (Real.sin θ) ^ 2 / 4 * symmetricFrobeniusInner q q ≤
      commonAngleContrastSq θ (angleSymmetricFromSix q) := by
  have h := common_angle_gap_identity θ q
  have hsum : 0 ≤ (q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2 := by positivity
  have hfirst : 0 ≤ (1 - Real.cos θ) ^ 2 / 2 *
      ((q 1) ^ 2 + (q 3) ^ 2 + (q 4) ^ 2) := by positivity
  have hsecond : 0 ≤ (Real.sin θ) ^ 2 / 4 *
      (q 0 + q 2 + q 5) ^ 2 := by positivity
  linarith

theorem quarter_turn_weakest_lower_bound (q : Fin 6 → ℝ) :
    (1 / 4 : ℝ) * symmetricFrobeniusInner q q ≤
      orthogonalAxisContrastSq (fun _ => Real.pi / 2)
        (angleSymmetricFromSix q) := by
  rw [orthogonal_axis_common_angle]
  have h := common_angle_weakest_lower_bound (Real.pi / 2) q
  simpa [Real.sin_pi_div_two] using h

/-- A normalized diagonal trace-free eigenvector exists independent
of all rotation angles. -/
def angleTraceFreeWitness : Fin 6 → ℝ := ![1, 0, -1, 0, 0, 0]

theorem angle_trace_free_witness_ne_zero : angleTraceFreeWitness ≠ 0 := by
  intro h
  have h0 := congrArg (fun q : Fin 6 → ℝ => q 0) h
  norm_num [angleTraceFreeWitness] at h0

theorem angle_trace_free_witness_frobenius_sq :
    symmetricFrobeniusInner angleTraceFreeWitness angleTraceFreeWitness = 2 := by
  norm_num [symmetricFrobeniusInner, angleTraceFreeWitness]

theorem angle_trace_free_witness_is_diagonal :
    angleSymmetricFromSix angleTraceFreeWitness =
      diagonalTraceFree 1 (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [angleSymmetricFromSix, angleTraceFreeWitness,
      diagonalTraceFree, symmetricCorrelation]

theorem angle_trace_free_witness_common_energy (θ : ℝ) :
    commonAngleContrastSq θ
      (angleSymmetricFromSix angleTraceFreeWitness) =
      (Real.sin θ) ^ 2 / 4 *
        symmetricFrobeniusInner angleTraceFreeWitness angleTraceFreeWitness := by
  rw [angle_trace_free_witness_is_diagonal,
    ← orthogonal_axis_common_angle,
    orthogonal_axis_diagonal_trace_free_formula,
    angle_trace_free_witness_frobenius_sq]
  ring

/-- The squared-sensitivity Rayleigh quotient, with the source's
Frobenius denominator and unweighted nine-contrast numerator. -/
noncomputable def orthogonalAxisRayleigh
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) : ℝ :=
  orthogonalAxisContrastSq angles (angleSymmetricFromSix q) /
    symmetricFrobeniusInner q q

noncomputable def orthogonalAxisWeakest (angles : Fin 3 → ℝ) : ℝ :=
  sInf (Set.range (fun q : {q : Fin 6 → ℝ // q ≠ 0} =>
    orthogonalAxisRayleigh angles q.1))

/-- The least eigenvalue via the finite-dimensional Rayleigh infimum
of the actual six-by-six symmetric Gram operator. -/
noncomputable def orthogonalAxisLeastEigenvalue
    (angles : Fin 3 → ℝ) : ℝ :=
  ⨅ u : {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0},
    (inner ℝ ((orthogonalAxisGram angles).toEuclideanLin u.1) u.1) /
      ‖(u.1 : EuclideanSpace ℝ (Fin 6))‖ ^ 2

theorem orthogonal_axis_least_is_eigenvalue
    (angles : Fin 3 → ℝ) :
    Module.End.HasEigenvalue
      (orthogonalAxisGram angles).toEuclideanLin
      (orthogonalAxisLeastEigenvalue angles) := by
  have hsym : ((orthogonalAxisGram angles).toEuclideanLin).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (orthogonal_axis_gram_isHermitian angles)
  exact hsym.hasEigenvalue_iInf_of_finiteDimensional

theorem orthogonal_axis_euclidean_inner_eq_quadratic
    (angles : Fin 3 → ℝ) (u : EuclideanSpace ℝ (Fin 6)) :
    inner ℝ ((orthogonalAxisGram angles).toEuclideanLin u) u =
      ∑ i : Fin 6, u.ofLp i *
        (orthogonalAxisGram angles).mulVec u.ofLp i := by
  change (u.ofLp ⬝ᵥ (orthogonalAxisGram angles).mulVec u.ofLp) = _
  simp [dotProduct]

private theorem orthogonal_axis_least_rayleigh_bddBelow
    (angles : Fin 3 → ℝ) :
    BddBelow (Set.range (fun u :
      {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0} =>
      (inner ℝ ((orthogonalAxisGram angles).toEuclideanLin u.1) u.1) /
        ‖(u.1 : EuclideanSpace ℝ (Fin 6))‖ ^ 2)) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, rfl⟩
  apply div_nonneg
  · rw [orthogonal_axis_euclidean_inner_eq_quadratic]
    exact orthogonal_axis_euclidean_quadratic_nonneg angles u.1.ofLp
  · positivity

theorem orthogonal_axis_least_le_every_eigenvalue
    (angles : Fin 3 → ℝ) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue
      (orthogonalAxisGram angles).toEuclideanLin μ) :
    orthogonalAxisLeastEigenvalue angles ≤ μ := by
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have hle := ciInf_le (orthogonal_axis_least_rayleigh_bddBelow angles)
    (⟨u, hu.2⟩ : {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0})
  rw [hu.apply_eq_smul, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hle
  have hnorm : ‖u‖ ^ 2 ≠ 0 :=
    ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hu.2))
  simpa [orthogonalAxisLeastEigenvalue, hnorm] using hle

def angleTraceFreeEuclideanWitness : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 angleTraceFreeWitness

theorem angle_trace_free_euclidean_witness_ne_zero :
    angleTraceFreeEuclideanWitness ≠ 0 := by
  intro h
  have hq := congrArg (fun u : EuclideanSpace ℝ (Fin 6) => u.ofLp) h
  exact angle_trace_free_witness_ne_zero (by simpa [angleTraceFreeEuclideanWitness] using hq)

theorem angle_trace_free_euclidean_witness_norm_sq :
    ‖angleTraceFreeEuclideanWitness‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [angleTraceFreeEuclideanWitness,
    angleTraceFreeWitness, Fin.sum_univ_succ]

theorem angle_trace_free_euclidean_witness_quadratic
    (angles : Fin 3 → ℝ) :
    inner ℝ ((orthogonalAxisGram angles).toEuclideanLin
      angleTraceFreeEuclideanWitness) angleTraceFreeEuclideanWitness =
      ((Real.sin (angles 0)) ^ 2 +
       (Real.sin (angles 1)) ^ 2) / 4 := by
  rw [orthogonal_axis_euclidean_inner_eq_quadratic,
    orthogonal_axis_euclidean_quadratic_formula]
  norm_num [angleTraceFreeEuclideanWitness, angleTraceFreeWitness]
  ring

/-- The infimum is a genuine eigenvalue, and this diagonal
trace-free eigenvalue bound applies to every angle triple. -/
theorem orthogonal_axis_least_eigenvalue_le_quarter
    (angles : Fin 3 → ℝ) :
    orthogonalAxisLeastEigenvalue angles ≤ 1 / 4 := by
  have hle := ciInf_le (orthogonal_axis_least_rayleigh_bddBelow angles)
    (⟨angleTraceFreeEuclideanWitness,
      angle_trace_free_euclidean_witness_ne_zero⟩ :
      {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0})
  have h0 : (Real.sin (angles 0)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (angles 0),
      sq_nonneg (Real.cos (angles 0))]
  have h1 : (Real.sin (angles 1)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (angles 1),
      sq_nonneg (Real.cos (angles 1))]
  simp only [orthogonalAxisLeastEigenvalue] at hle ⊢
  rw [angle_trace_free_euclidean_witness_quadratic,
    angle_trace_free_euclidean_witness_norm_sq] at hle
  norm_num at hle ⊢
  linarith

/-- The common-angle least eigenvalue equals the first factor in
Proposition 6.1's exact spectrum. -/
theorem common_angle_least_eigenvalue_exact (θ : ℝ) :
    orthogonalAxisLeastEigenvalue (fun _ => θ) =
      (Real.sin θ) ^ 2 / 4 := by
  apply le_antisymm
  · have hle := ciInf_le
        (orthogonal_axis_least_rayleigh_bddBelow (fun _ => θ))
        (⟨angleTraceFreeEuclideanWitness,
          angle_trace_free_euclidean_witness_ne_zero⟩ :
          {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0})
    rw [angle_trace_free_euclidean_witness_quadratic,
      angle_trace_free_euclidean_witness_norm_sq] at hle
    unfold orthogonalAxisLeastEigenvalue
    nlinarith
  · haveI : Nonempty {u : EuclideanSpace ℝ (Fin 6) // u ≠ 0} :=
      ⟨⟨angleTraceFreeEuclideanWitness,
        angle_trace_free_euclidean_witness_ne_zero⟩⟩
    unfold orthogonalAxisLeastEigenvalue
    apply le_ciInf
    intro u
    have hden : 0 < ‖(u.1 : EuclideanSpace ℝ (Fin 6))‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr u.2)
    apply (le_div_iff₀ hden).mpr
    rw [orthogonal_axis_euclidean_inner_eq_quadratic,
      EuclideanSpace.real_norm_sq_eq]
    exact common_angle_euclidean_quadratic_lower θ u.1.ofLp

theorem quarter_turn_least_eigenvalue_exact :
    orthogonalAxisLeastEigenvalue (fun _ => Real.pi / 2) = 1 / 4 := by
  simpa [Real.sin_pi_div_two] using
    common_angle_least_eigenvalue_exact (Real.pi / 2)

private theorem orthogonal_axis_rayleigh_nonneg
    (angles : Fin 3 → ℝ) (q : Fin 6 → ℝ) (hq : q ≠ 0) :
    0 ≤ orthogonalAxisRayleigh angles q := by
  exact div_nonneg (orthogonal_axis_contrast_nonneg _ _)
    (le_of_lt (symmetric_frobenius_sq_pos q hq))

private theorem orthogonal_axis_rayleigh_range_bddBelow
    (angles : Fin 3 → ℝ) :
    BddBelow (Set.range (fun q : {q : Fin 6 → ℝ // q ≠ 0} =>
      orthogonalAxisRayleigh angles q.1)) := by
  refine ⟨0, ?_⟩
  rintro r ⟨q, rfl⟩
  exact orthogonal_axis_rayleigh_nonneg angles q.1 q.2

private theorem orthogonal_axis_rayleigh_range_nonempty
    (angles : Fin 3 → ℝ) :
    (Set.range (fun q : {q : Fin 6 → ℝ // q ≠ 0} =>
      orthogonalAxisRayleigh angles q.1)).Nonempty := by
  exact ⟨orthogonalAxisRayleigh angles angleTraceFreeWitness,
    ⟨⟨angleTraceFreeWitness, angle_trace_free_witness_ne_zero⟩, rfl⟩⟩

theorem angle_trace_free_witness_rayleigh_le_quarter
    (angles : Fin 3 → ℝ) :
    orthogonalAxisRayleigh angles angleTraceFreeWitness ≤ 1 / 4 := by
  have hbound := orthogonal_axis_diagonal_trace_free_bound angles 1 (-1)
  rw [diagonal_trace_free_frobenius_sq] at hbound
  have henergy : orthogonalAxisContrastSq angles
      (angleSymmetricFromSix angleTraceFreeWitness) ≤ 1 / 2 := by
    rw [angle_trace_free_witness_is_diagonal]
    norm_num at hbound ⊢
    exact hbound
  unfold orthogonalAxisRayleigh
  rw [angle_trace_free_witness_frobenius_sq]
  norm_num at henergy ⊢
  linarith

theorem orthogonal_axis_weakest_le_quarter
    (angles : Fin 3 → ℝ) :
    orthogonalAxisWeakest angles ≤ 1 / 4 := by
  have hw : orthogonalAxisRayleigh angles angleTraceFreeWitness ∈
      Set.range (fun q : {q : Fin 6 → ℝ // q ≠ 0} =>
        orthogonalAxisRayleigh angles q.1) :=
    ⟨⟨angleTraceFreeWitness, angle_trace_free_witness_ne_zero⟩, rfl⟩
  exact (csInf_le (orthogonal_axis_rayleigh_range_bddBelow angles) hw).trans
    (angle_trace_free_witness_rayleigh_le_quarter angles)

theorem common_angle_rayleigh_lower
    (θ : ℝ) (q : Fin 6 → ℝ) (hq : q ≠ 0) :
    (Real.sin θ) ^ 2 / 4 ≤
      orthogonalAxisRayleigh (fun _ => θ) q := by
  unfold orthogonalAxisRayleigh
  rw [orthogonal_axis_common_angle]
  exact (le_div_iff₀ (symmetric_frobenius_sq_pos q hq)).mpr
    (common_angle_weakest_lower_bound θ q)

theorem angle_trace_free_witness_common_rayleigh (θ : ℝ) :
    orthogonalAxisRayleigh (fun _ => θ) angleTraceFreeWitness =
      (Real.sin θ) ^ 2 / 4 := by
  unfold orthogonalAxisRayleigh
  rw [orthogonal_axis_common_angle,
    angle_trace_free_witness_common_energy]
  have hne : symmetricFrobeniusInner angleTraceFreeWitness
      angleTraceFreeWitness ≠ 0 :=
    ne_of_gt (symmetric_frobenius_sq_pos _ angle_trace_free_witness_ne_zero)
  field_simp

/-- For one common angle, the weakest squared sensitivity is exactly
the diagonal trace-free eigenvalue. -/
theorem common_angle_weakest_exact (θ : ℝ) :
    orthogonalAxisWeakest (fun _ => θ) = (Real.sin θ) ^ 2 / 4 := by
  apply le_antisymm
  · have hw : orthogonalAxisRayleigh (fun _ => θ) angleTraceFreeWitness ∈
        Set.range (fun q : {q : Fin 6 → ℝ // q ≠ 0} =>
          orthogonalAxisRayleigh (fun _ => θ) q.1) :=
      ⟨⟨angleTraceFreeWitness, angle_trace_free_witness_ne_zero⟩, rfl⟩
    calc
      orthogonalAxisWeakest (fun _ => θ) ≤
          orthogonalAxisRayleigh (fun _ => θ) angleTraceFreeWitness :=
        csInf_le (orthogonal_axis_rayleigh_range_bddBelow _) hw
      _ = _ := angle_trace_free_witness_common_rayleigh θ
  · apply le_csInf (orthogonal_axis_rayleigh_range_nonempty _)
    rintro r ⟨q, rfl⟩
    exact common_angle_rayleigh_lower θ q.1 q.2

/-- Quarter-turns attain the universal orthogonal-axis upper bound. -/
theorem quarter_turn_weakest_exact :
    orthogonalAxisWeakest (fun _ => Real.pi / 2) = 1 / 4 := by
  simpa [Real.sin_pi_div_two] using
    common_angle_weakest_exact (Real.pi / 2)

/-- The three clauses of frozen PUB05 Corollary 6.2. The quantified
design class fixes the mutually orthogonal source axes `x,y,z` while
allowing all three rotation angles to vary independently. -/
theorem orthogonal_axis_weakest_sensitivity_optimum :
    (∀ angles : Fin 3 → ℝ,
      orthogonalAxisLeastEigenvalue angles ≤ 1 / 4) ∧
    orthogonalAxisLeastEigenvalue (fun _ => Real.pi / 2) = 1 / 4 ∧
    (∀ θ : ℝ,
      orthogonalAxisLeastEigenvalue (fun _ => θ) =
        (Real.sin θ) ^ 2 / 4) := by
  exact ⟨orthogonal_axis_least_eigenvalue_le_quarter,
    quarter_turn_least_eigenvalue_exact,
    common_angle_least_eigenvalue_exact⟩

end Continuance.SpinReadout
