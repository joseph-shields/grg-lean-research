import Continuance.TidalReconstruction.LocalMetric
import Continuance.TidalReconstruction.Whitening
import Continuance.TidalReconstruction.SpectralPerturbation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# One-channel perturbations for PUB03 Proposition 8.1

The source uses the Euclidean operator norm and changes either the skew
record or the second shape derivative while keeping the other inputs fixed.
-/

namespace Continuance.TidalReconstruction

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {dimension : ℕ}

private abbrev Square (dimension : ℕ) :=
  Matrix (Fin dimension) (Fin dimension) ℝ

/-- Source formula for the symmetric ordinary tidal representative. -/
noncomputable def reconstructedTide
    (gram derivative second skew : Square dimension) : Square dimension :=
  let root := positiveGramInverseSqrt gram
  root * materialTidalForm gram⁻¹ derivative second skew * root

/-- The source material form responds linearly to its second-derivative input. -/
theorem material_second_difference
    (gramInverse derivative second skew error : Square dimension) :
    materialTidalForm gramInverse derivative (second + error) skew -
      materialTidalForm gramInverse derivative second skew =
      -(1 / 2 : ℝ) • error := by
  simp only [materialTidalForm, smul_add]
  abel
  simp

/-- Exact expansion before whitening when only the skew record changes. -/
theorem material_skew_difference
    (gramInverse derivative second skew error : Square dimension) :
    materialTidalForm gramInverse derivative second (skew + error) -
      materialTidalForm gramInverse derivative second skew =
      (1 / 4 : ℝ) •
        (((derivative - skew) * gramInverse * error) -
          (error * gramInverse * (derivative + skew)) -
          (error * gramInverse * error)) := by
  simp only [materialTidalForm, Matrix.mul_add, Matrix.add_mul,
    Matrix.sub_mul, smul_add, smul_sub]
  module

/-- Perturbing only the second derivative has an exact linear effect. -/
theorem reconstructed_tide_second_difference
    (gram derivative second skew error : Square dimension) :
    reconstructedTide gram derivative (second + error) skew -
      reconstructedTide gram derivative second skew =
      -(1 / 2 : ℝ) •
        (positiveGramInverseSqrt gram * error * positiveGramInverseSqrt gram) := by
  simp only [reconstructedTide]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub,
    material_second_difference]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The skew perturbation has two cross terms and one quadratic term. -/
theorem reconstructed_tide_skew_difference
    (gram derivative second skew error : Square dimension) :
    reconstructedTide gram derivative second (skew + error) -
      reconstructedTide gram derivative second skew =
      (1 / 4 : ℝ) •
        (positiveGramInverseSqrt gram *
          (((derivative - skew) * gram⁻¹ * error) -
            (error * gram⁻¹ * (derivative + skew)) -
            (error * gram⁻¹ * error)) *
          positiveGramInverseSqrt gram) := by
  simp only [reconstructedTide]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub,
    material_skew_difference]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Two-sided whitening costs at most the square of its operator norm. -/
theorem whitened_error_norm_le
    (root error : Square dimension) :
    ‖root * error * root‖ ≤ ‖root‖ ^ 2 * ‖error‖ := by
  calc
    ‖root * error * root‖ ≤ ‖root * error‖ * ‖root‖ :=
      norm_mul_le _ _
    _ ≤ (‖root‖ * ‖error‖) * ‖root‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖root‖ ^ 2 * ‖error‖ := by ring

/-- For positive Gram data, the squared norm of its canonical inverse
square root is exactly the norm of the inverse Gram matrix. -/
theorem inverse_root_norm_sq_eq_inverse_norm
    (gram : Square dimension) (positive : gram.PosDef) :
    ‖positiveGramInverseSqrt gram‖ ^ 2 = ‖gram⁻¹‖ := by
  obtain ⟨_, symmetric, square, _, _⟩ :=
    positive_gram_inverse_sqrt_data gram positive
  have h := Matrix.l2_opNorm_conjTranspose_mul_self
    (positiveGramInverseSqrt gram)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, symmetric, square] at h
  simpa only [pow_two] using h.symm

/-- A spectral lower bound for a positive Gram matrix gives the
corresponding Euclidean operator-norm bound on its inverse. -/
theorem positive_gram_inverse_norm_le_of_spectrum_lower
    (gram : Square dimension) (positive : gram.PosDef)
    (mu : ℝ) (mu_positive : 0 < mu)
    (lower : ∀ value ∈ spectrum ℝ gram, mu ≤ value) :
    ‖gram⁻¹‖ ≤ 1 / mu := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [← cfc_ringInverse_id (R := ℝ) gram positive.isUnit]
  apply norm_cfc_le (by positivity)
  intro value inSpectrum
  have value_positive : 0 < value :=
    lt_of_lt_of_le mu_positive (lower value inSpectrum)
  simpa [Real.norm_eq_abs, abs_of_pos value_positive] using
    (one_div_le_one_div_of_le mu_positive (lower value inSpectrum))

/-- The manuscript's smallest Gram eigenvalue, defined independently
of any arbitrary ordering of eigenvectors. -/
noncomputable def gramLeastEigenvalue [NeZero dimension]
    (gram : Square dimension) (positive : gram.PosDef) : ℝ :=
  (Finset.univ.image positive.isHermitian.eigenvalues).min' (by simp)

theorem gram_least_eigenvalue_positive [NeZero dimension]
    (gram : Square dimension) (positive : gram.PosDef) :
    0 < gramLeastEigenvalue gram positive := by
  have member := Finset.min'_mem
    (Finset.univ.image positive.isHermitian.eigenvalues)
    (by simp : (Finset.univ.image positive.isHermitian.eigenvalues).Nonempty)
  obtain ⟨index, _, equality⟩ := Finset.mem_image.mp member
  change 0 < (Finset.univ.image positive.isHermitian.eigenvalues).min' _
  rw [← equality]
  exact positive.eigenvalues_pos index

theorem gram_least_eigenvalue_le_spectrum [NeZero dimension]
    (gram : Square dimension) (positive : gram.PosDef)
    (value : ℝ) (member : value ∈ spectrum ℝ gram) :
    gramLeastEigenvalue gram positive ≤ value := by
  rw [positive.isHermitian.spectrum_real_eq_range_eigenvalues] at member
  obtain ⟨index, rfl⟩ := member
  change (Finset.univ.image positive.isHermitian.eigenvalues).min' _ ≤
    positive.isHermitian.eigenvalues index
  exact Finset.min'_le
    (Finset.univ.image positive.isHermitian.eigenvalues)
    (positive.isHermitian.eigenvalues index)
    (Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩)

theorem gram_inverse_norm_le_reciprocal_least_eigenvalue [NeZero dimension]
    (gram : Square dimension) (positive : gram.PosDef) :
    ‖gram⁻¹‖ ≤ 1 / gramLeastEigenvalue gram positive :=
  positive_gram_inverse_norm_le_of_spectrum_lower gram positive
    (gramLeastEigenvalue gram positive)
    (gram_least_eigenvalue_positive gram positive)
    (gram_least_eigenvalue_le_spectrum gram positive)

/-- The source material matrix is symmetric for symmetric H and K,
skew W, and positive Gram data. -/
theorem material_tidal_form_symmetric_of_source
    (gram derivative second skew : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew) :
    (materialTidalForm gram⁻¹ derivative second skew).transpose =
      materialTidalForm gram⁻¹ derivative second skew := by
  have gram_symmetric : gram.transpose = gram := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      positive.isHermitian.eq
  have inverse_symmetric : (gram⁻¹).transpose = gram⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gram_symmetric]
  simp only [materialTidalForm, Matrix.transpose_sub,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
    derivative_symmetric, second_symmetric, skew_symmetric,
    inverse_symmetric]
  congr 1
  noncomm_ring

theorem reconstructed_tide_symmetric_of_source
    (gram derivative second skew : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew) :
    (reconstructedTide gram derivative second skew).transpose =
      reconstructedTide gram derivative second skew := by
  have root_symmetric :=
    (positive_gram_inverse_sqrt_data gram positive).2.1
  have material_symmetric :=
    material_tidal_form_symmetric_of_source gram derivative second skew
      positive derivative_symmetric second_symmetric skew_symmetric
  simp [reconstructedTide, Matrix.transpose_mul, root_symmetric,
    material_symmetric, Matrix.mul_assoc]

theorem reconstructed_tide_skew_perturbed_symmetric
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew)
    (error_skew : error.transpose = -error) :
    (reconstructedTide gram derivative second (skew + error)).transpose =
      reconstructedTide gram derivative second (skew + error) := by
  have perturbed_skew : (skew + error).transpose = -(skew + error) := by
    rw [Matrix.transpose_add, skew_symmetric, error_skew]
    abel
  exact reconstructed_tide_symmetric_of_source gram derivative second
    (skew + error) positive derivative_symmetric second_symmetric perturbed_skew

theorem reconstructed_tide_second_perturbed_symmetric
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew)
    (error_symmetric : error.transpose = error) :
    (reconstructedTide gram derivative (second + error) skew).transpose =
      reconstructedTide gram derivative (second + error) skew := by
  have perturbed_second : (second + error).transpose = second + error := by
    rw [Matrix.transpose_add, second_symmetric, error_symmetric]
  exact reconstructed_tide_symmetric_of_source gram derivative
    (second + error) skew positive derivative_symmetric perturbed_second
    skew_symmetric

theorem triple_product_norm_le
    (first middle last : Square dimension) :
    ‖first * middle * last‖ ≤ ‖first‖ * ‖middle‖ * ‖last‖ := by
  calc
    ‖first * middle * last‖ ≤ ‖first * middle‖ * ‖last‖ :=
      norm_mul_le _ _
    _ ≤ (‖first‖ * ‖middle‖) * ‖last‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)

/-- The exact source expansion has the stated one-channel quadratic
operator-norm bound before whitening. -/
theorem skew_material_change_norm_le
    (gramInverse derivative skew error : Square dimension) :
    ‖(derivative - skew) * gramInverse * error -
        error * gramInverse * (derivative + skew) -
        error * gramInverse * error‖ ≤
      (2 * (‖derivative‖ + ‖skew‖) * ‖error‖ + ‖error‖ ^ 2) *
        ‖gramInverse‖ := by
  let first := (derivative - skew) * gramInverse * error
  let second := error * gramInverse * (derivative + skew)
  let third := error * gramInverse * error
  have hfirst : ‖first‖ ≤
      (‖derivative‖ + ‖skew‖) * ‖gramInverse‖ * ‖error‖ := by
    calc
      ‖first‖ ≤ ‖derivative - skew‖ * ‖gramInverse‖ * ‖error‖ :=
        triple_product_norm_le _ _ _
      _ ≤ (‖derivative‖ + ‖skew‖) * ‖gramInverse‖ * ‖error‖ := by
        gcongr
        exact norm_sub_le derivative skew
  have hsecond : ‖second‖ ≤
      ‖error‖ * ‖gramInverse‖ * (‖derivative‖ + ‖skew‖) := by
    calc
      ‖second‖ ≤ ‖error‖ * ‖gramInverse‖ * ‖derivative + skew‖ :=
        triple_product_norm_le _ _ _
      _ ≤ ‖error‖ * ‖gramInverse‖ * (‖derivative‖ + ‖skew‖) := by
        gcongr
        exact norm_add_le derivative skew
  have hthird : ‖third‖ ≤
      ‖error‖ * ‖gramInverse‖ * ‖error‖ :=
    triple_product_norm_le _ _ _
  have htriangle : ‖first - second - third‖ ≤
      ‖first‖ + ‖second‖ + ‖third‖ := by
    calc
      ‖first - second - third‖ ≤ ‖first - second‖ + ‖third‖ :=
        norm_sub_le _ _
      _ ≤ (‖first‖ + ‖second‖) + ‖third‖ := by
        gcongr
        exact norm_sub_le _ _
  dsimp [first, second, third] at *
  calc
    _ ≤ ‖first‖ + ‖second‖ + ‖third‖ := htriangle
    _ ≤ (‖derivative‖ + ‖skew‖) * ‖gramInverse‖ * ‖error‖ +
        (‖error‖ * ‖gramInverse‖ * (‖derivative‖ + ‖skew‖)) +
        ‖error‖ * ‖gramInverse‖ * ‖error‖ := by
      gcongr
    _ = (2 * (‖derivative‖ + ‖skew‖) * ‖error‖ + ‖error‖ ^ 2) *
        ‖gramInverse‖ := by ring

/-- The K-only operator-norm estimate, assuming the exact inverse-root
bound implied by the smallest Gram eigenvalue. -/
theorem reconstructed_tide_second_norm_le
    (gram derivative second skew error : Square dimension)
    (mu : ℝ) (mu_positive : 0 < mu)
    (root_bound : ‖positiveGramInverseSqrt gram‖ ^ 2 ≤ 1 / mu) :
    ‖reconstructedTide gram derivative (second + error) skew -
        reconstructedTide gram derivative second skew‖ ≤
      ‖error‖ / (2 * mu) := by
  rw [reconstructed_tide_second_difference]
  have h := whitened_error_norm_le (positiveGramInverseSqrt gram) error
  have hnorm : ‖-(1 / 2 : ℝ) •
      (positiveGramInverseSqrt gram * error * positiveGramInverseSqrt gram)‖ =
      (1 / 2 : ℝ) *
        ‖positiveGramInverseSqrt gram * error * positiveGramInverseSqrt gram‖ := by
    simp [norm_smul]
  rw [hnorm]
  have hroot : ‖positiveGramInverseSqrt gram‖ ^ 2 * ‖error‖ ≤
      (1 / mu) * ‖error‖ :=
    mul_le_mul_of_nonneg_right root_bound (norm_nonneg _)
  have hmu : 0 ≤ (1 / 2 : ℝ) := by norm_num
  calc
    (1 / 2 : ℝ) *
        ‖positiveGramInverseSqrt gram * error * positiveGramInverseSqrt gram‖
        ≤ (1 / 2 : ℝ) *
          (‖positiveGramInverseSqrt gram‖ ^ 2 * ‖error‖) :=
      mul_le_mul_of_nonneg_left h hmu
    _ ≤ (1 / 2 : ℝ) * ((1 / mu) * ‖error‖) :=
      mul_le_mul_of_nonneg_left hroot hmu
    _ = ‖error‖ / (2 * mu) := by
      field_simp

/-- The W-only change before inserting the Gram conditioning bound. -/
theorem reconstructed_tide_skew_norm_core
    (gram derivative second skew error : Square dimension) :
    ‖reconstructedTide gram derivative second (skew + error) -
        reconstructedTide gram derivative second skew‖ ≤
      (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 *
        (2 * (‖derivative‖ + ‖skew‖) * ‖error‖ + ‖error‖ ^ 2) *
        ‖gram⁻¹‖ := by
  rw [reconstructed_tide_skew_difference]
  let change := (derivative - skew) * gram⁻¹ * error -
      error * gram⁻¹ * (derivative + skew) -
      error * gram⁻¹ * error
  have hwhiten := whitened_error_norm_le
    (positiveGramInverseSqrt gram) change
  have hmaterial := skew_material_change_norm_le
    (gram⁻¹) derivative skew error
  have hnorm :
      ‖(1 / 4 : ℝ) •
        (positiveGramInverseSqrt gram * change *
          positiveGramInverseSqrt gram)‖ =
        (1 / 4 : ℝ) *
          ‖positiveGramInverseSqrt gram * change *
            positiveGramInverseSqrt gram‖ := by
    simp [norm_smul]
  rw [hnorm]
  calc
    (1 / 4 : ℝ) *
        ‖positiveGramInverseSqrt gram * change *
          positiveGramInverseSqrt gram‖
        ≤ (1 / 4 : ℝ) *
          (‖positiveGramInverseSqrt gram‖ ^ 2 * ‖change‖) := by
      exact mul_le_mul_of_nonneg_left hwhiten (by norm_num)
    _ ≤ (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 *
        ((2 * (‖derivative‖ + ‖skew‖) * ‖error‖ + ‖error‖ ^ 2) *
          ‖gram⁻¹‖) := by
      have hcoeff : 0 ≤
          (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 := by positivity
      simpa only [mul_assoc, change] using
        mul_le_mul_of_nonneg_left hmaterial hcoeff
    _ = (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 *
        (2 * (‖derivative‖ + ‖skew‖) * ‖error‖ + ‖error‖ ^ 2) *
          ‖gram⁻¹‖ := by ring

/-- The source W-only operator-norm expression after inserting explicit
Gram-conditioning and error-budget bounds. -/
theorem reconstructed_tide_skew_norm_le
    (gram derivative second skew error : Square dimension)
    (mu epsilon : ℝ) (mu_positive : 0 < mu)
    (error_budget : ‖error‖ ≤ epsilon)
    (root_bound : ‖positiveGramInverseSqrt gram‖ ^ 2 ≤ 1 / mu)
    (inverse_bound : ‖gram⁻¹‖ ≤ 1 / mu) :
    ‖reconstructedTide gram derivative second (skew + error) -
        reconstructedTide gram derivative second skew‖ ≤
      (2 * (‖derivative‖ + ‖skew‖) * epsilon + epsilon ^ 2) /
        (4 * mu ^ 2) := by
  have epsilon_nonnegative : 0 ≤ epsilon :=
    (norm_nonneg error).trans error_budget
  let base := ‖derivative‖ + ‖skew‖
  have base_nonnegative : 0 ≤ base := by
    dsimp [base]
    positivity
  have error_nonnegative : 0 ≤ ‖error‖ := norm_nonneg _
  have poly_nonnegative :
      0 ≤ 2 * base * ‖error‖ + ‖error‖ ^ 2 := by positivity
  have budget_poly_nonnegative :
      0 ≤ 2 * base * epsilon + epsilon ^ 2 := by positivity
  have hpoly :
      2 * base * ‖error‖ + ‖error‖ ^ 2 ≤
        2 * base * epsilon + epsilon ^ 2 := by
    have hsq : 0 ≤ (epsilon - ‖error‖) * (epsilon + ‖error‖) :=
      mul_nonneg (sub_nonneg.mpr error_budget)
        (add_nonneg epsilon_nonnegative error_nonnegative)
    have hlinear : 0 ≤ 2 * base * (epsilon - ‖error‖) := by positivity
    nlinarith
  have hroot_nonnegative :
      0 ≤ ‖positiveGramInverseSqrt gram‖ ^ 2 := by positivity
  have hmu_nonnegative : 0 ≤ 1 / mu := by positivity
  calc
    _ ≤ (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 *
        (2 * base * ‖error‖ + ‖error‖ ^ 2) * ‖gram⁻¹‖ := by
      simpa only [base] using
        reconstructed_tide_skew_norm_core gram derivative second skew error
    _ ≤ (1 / 4 : ℝ) * ‖positiveGramInverseSqrt gram‖ ^ 2 *
        (2 * base * epsilon + epsilon ^ 2) * ‖gram⁻¹‖ := by
      gcongr
    _ ≤ (1 / 4 : ℝ) * (1 / mu) *
        (2 * base * epsilon + epsilon ^ 2) * ‖gram⁻¹‖ := by
      gcongr
    _ ≤ (1 / 4 : ℝ) * (1 / mu) *
        (2 * base * epsilon + epsilon ^ 2) * (1 / mu) := by
      gcongr
    _ = (2 * (‖derivative‖ + ‖skew‖) * epsilon + epsilon ^ 2) /
        (4 * mu ^ 2) := by
      dsimp [base]
      field_simp

/-- Complete K-only matrix-norm bound with μ equal to the actual smallest
eigenvalue of the positive Gram matrix. -/
theorem reconstructed_tide_second_norm_le_least_eigenvalue
    [NeZero dimension]
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef) :
    ‖reconstructedTide gram derivative (second + error) skew -
        reconstructedTide gram derivative second skew‖ ≤
      ‖error‖ / (2 * gramLeastEigenvalue gram positive) := by
  have inverse_bound :=
    gram_inverse_norm_le_reciprocal_least_eigenvalue gram positive
  have root_bound : ‖positiveGramInverseSqrt gram‖ ^ 2 ≤
      1 / gramLeastEigenvalue gram positive := by
    rw [inverse_root_norm_sq_eq_inverse_norm gram positive]
    exact inverse_bound
  exact reconstructed_tide_second_norm_le gram derivative second skew error
    (gramLeastEigenvalue gram positive)
    (gram_least_eigenvalue_positive gram positive) root_bound

/-- Complete W-only matrix-norm bound with μ equal to the actual smallest
Gram eigenvalue. -/
theorem reconstructed_tide_skew_norm_le_least_eigenvalue
    [NeZero dimension]
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef) (epsilon : ℝ)
    (error_budget : ‖error‖ ≤ epsilon) :
    ‖reconstructedTide gram derivative second (skew + error) -
        reconstructedTide gram derivative second skew‖ ≤
      (2 * (‖derivative‖ + ‖skew‖) * epsilon + epsilon ^ 2) /
        (4 * (gramLeastEigenvalue gram positive) ^ 2) := by
  have inverse_bound :=
    gram_inverse_norm_le_reciprocal_least_eigenvalue gram positive
  have root_bound : ‖positiveGramInverseSqrt gram‖ ^ 2 ≤
      1 / gramLeastEigenvalue gram positive := by
    rw [inverse_root_norm_sq_eq_inverse_norm gram positive]
    exact inverse_bound
  exact reconstructed_tide_skew_norm_le gram derivative second skew error
    (gramLeastEigenvalue gram positive) epsilon
    (gram_least_eigenvalue_positive gram positive)
    error_budget root_bound inverse_bound

/-- Source symmetric and skew data make the ordinary reconstructed tide a
real Hermitian matrix, so its eigenvalues are real and ordered. -/
theorem reconstructed_tide_hermitian_of_source
    (gram derivative second skew : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew) :
    (reconstructedTide gram derivative second skew).IsHermitian := by
  simpa only [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    reconstructed_tide_symmetric_of_source gram derivative second skew
      positive derivative_symmetric second_symmetric skew_symmetric

/-- The K-only formula of Proposition 8.1 for every ordered eigenvalue,
including repeated eigenvalues. The Hermitian witnesses follow from the
source's symmetry hypotheses. -/
theorem reconstructed_tide_second_ordered_eigenvalues_le
    [NeZero dimension]
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew)
    (error_symmetric : error.transpose = error) :
    ∃ (base : (reconstructedTide gram derivative second skew).IsHermitian)
      (perturbed :
        (reconstructedTide gram derivative (second + error) skew).IsHermitian),
      ∀ i : Fin dimension,
        |perturbed.eigenvalues i - base.eigenvalues i| ≤
          ‖error‖ / (2 * gramLeastEigenvalue gram positive) := by
  have base := reconstructed_tide_hermitian_of_source gram derivative second
    skew positive derivative_symmetric second_symmetric skew_symmetric
  have perturbed_symmetric :=
    reconstructed_tide_second_perturbed_symmetric gram derivative second skew
      error positive derivative_symmetric second_symmetric skew_symmetric
      error_symmetric
  have perturbed :
      (reconstructedTide gram derivative (second + error) skew).IsHermitian := by
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      perturbed_symmetric
  refine ⟨base, perturbed, fun i => ?_⟩
  exact (abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    _ _ perturbed base i).trans
      (reconstructed_tide_second_norm_le_least_eigenvalue
        gram derivative second skew error positive)

/-- The W-only formula of Proposition 8.1 for every ordered eigenvalue,
including repeated eigenvalues. -/
theorem reconstructed_tide_skew_ordered_eigenvalues_le
    [NeZero dimension]
    (gram derivative second skew error : Square dimension)
    (positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_symmetric : skew.transpose = -skew)
    (error_skew : error.transpose = -error)
    (epsilon : ℝ) (error_budget : ‖error‖ ≤ epsilon) :
    ∃ (base : (reconstructedTide gram derivative second skew).IsHermitian)
      (perturbed :
        (reconstructedTide gram derivative second (skew + error)).IsHermitian),
      ∀ i : Fin dimension,
        |perturbed.eigenvalues i - base.eigenvalues i| ≤
          (2 * (‖derivative‖ + ‖skew‖) * epsilon + epsilon ^ 2) /
            (4 * (gramLeastEigenvalue gram positive) ^ 2) := by
  have base := reconstructed_tide_hermitian_of_source gram derivative second
    skew positive derivative_symmetric second_symmetric skew_symmetric
  have perturbed_symmetric :=
    reconstructed_tide_skew_perturbed_symmetric gram derivative second skew
      error positive derivative_symmetric second_symmetric skew_symmetric
      error_skew
  have perturbed :
      (reconstructedTide gram derivative second (skew + error)).IsHermitian := by
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      perturbed_symmetric
  refine ⟨base, perturbed, fun i => ?_⟩
  exact (abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    _ _ perturbed base i).trans
      (reconstructed_tide_skew_norm_le_least_eigenvalue
        gram derivative second skew error positive epsilon error_budget)

end Continuance.TidalReconstruction
