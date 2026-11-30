import Continuance.TidalReconstruction.OneChannelBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Simultaneous perturbations for PUB03 Theorem 8.2

The Gram error affects the inverse and its positive square root. This file
keeps each source-level perturbation obligation explicit.
-/

namespace Continuance.TidalReconstruction

open scoped MatrixOrder Matrix.Norms.L2Operator

variable {dimension : ℕ}

private abbrev Square (dimension : ℕ) :=
  Matrix (Fin dimension) (Fin dimension) ℝ

/-- A Gram error smaller than the actual least Gram eigenvalue preserves
positive definiteness. The proof uses the checked ordered matrix Weyl bound. -/
theorem gram_posDef_of_norm_error_lt_least_eigenvalue
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (error_symmetric : error.transpose = error)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive) :
    (gram + error).PosDef := by
  have gram_symmetric : gram.transpose = gram := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      positive.isHermitian.eq
  have perturbed_symmetric : (gram + error).transpose = gram + error := by
    rw [Matrix.transpose_add, gram_symmetric, error_symmetric]
  have perturbed_hermitian : (gram + error).IsHermitian := by
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using perturbed_symmetric
  apply perturbed_hermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have spectral_bound := abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    (gram + error) gram perturbed_hermitian positive.isHermitian i
  have least_le := gram_least_eigenvalue_le_spectrum gram positive
    (positive.isHermitian.eigenvalues i)
    (positive.isHermitian.eigenvalues_mem_spectrum_real i)
  have lower := (abs_le.mp spectral_bound).1
  have norm_change : ‖gram + error - gram‖ = ‖error‖ := by
    congr 1
    abel
  rw [norm_change] at lower
  linarith

/-- Every perturbed Gram eigenvalue is at least μ−ε₀, where μ is the
actual least eigenvalue of the unperturbed Gram matrix. -/
theorem perturbed_gram_eigenvalues_ge
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (i : Fin dimension) :
    gramLeastEigenvalue gram positive - budget ≤
      perturbed.isHermitian.eigenvalues i := by
  have spectral_bound := abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    (gram + error) gram perturbed.isHermitian positive.isHermitian i
  have least_le := gram_least_eigenvalue_le_spectrum gram positive
    (positive.isHermitian.eigenvalues i)
    (positive.isHermitian.eigenvalues_mem_spectrum_real i)
  have lower := (abs_le.mp spectral_bound).1
  have norm_change : ‖gram + error - gram‖ = ‖error‖ := by
    congr 1
    abel
  rw [norm_change] at lower
  linarith

/-- The perturbed inverse Gram matrix has the stated conditioning bound. -/
theorem perturbed_gram_inverse_norm_le
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive) :
    ‖(gram + error)⁻¹‖ ≤
      1 / (gramLeastEigenvalue gram positive - budget) := by
  have nu_positive : 0 < gramLeastEigenvalue gram positive - budget := by
    linarith
  apply positive_gram_inverse_norm_le_of_spectrum_lower
    (gram + error) perturbed
    (gramLeastEigenvalue gram positive - budget) nu_positive
  intro value member
  rw [perturbed.isHermitian.spectrum_real_eq_range_eigenvalues] at member
  obtain ⟨i, rfl⟩ := member
  exact perturbed_gram_eigenvalues_ge gram error positive perturbed
    budget error_bound i

/-- Resolvent identity and the two Gram conditioning bounds give the
manuscript's inverse perturbation estimate. -/
theorem perturbed_gram_inverse_difference_norm_le
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive) :
    ‖(gram + error)⁻¹ - gram⁻¹‖ ≤
      budget / ((gramLeastEigenvalue gram positive) *
        (gramLeastEigenvalue gram positive - budget)) := by
  let mu := gramLeastEigenvalue gram positive
  let nu := mu - budget
  have mu_positive : 0 < mu := gram_least_eigenvalue_positive gram positive
  have nu_positive : 0 < nu := by dsimp [nu, mu]; linarith
  have gram_bound : ‖gram⁻¹‖ ≤ 1 / mu :=
    gram_inverse_norm_le_reciprocal_least_eigenvalue gram positive
  have perturbed_bound : ‖(gram + error)⁻¹‖ ≤ 1 / nu :=
    perturbed_gram_inverse_norm_le gram error positive perturbed
      budget error_bound budget_lt
  have identity : (gram + error)⁻¹ - gram⁻¹ =
      (gram + error)⁻¹ * (-error) * gram⁻¹ := by
    rw [Matrix.inv_sub_inv (iff_of_true perturbed.isUnit positive.isUnit)]
    congr 1
    abel
  rw [identity]
  have budget_nonneg : 0 ≤ budget := (norm_nonneg error).trans error_bound
  have product_bound := triple_product_norm_le
    (gram + error)⁻¹ (-error) gram⁻¹
  simp only [norm_neg] at product_bound
  calc
    ‖(gram + error)⁻¹ * (-error) * gram⁻¹‖ ≤
        ‖(gram + error)⁻¹‖ * ‖error‖ * ‖gram⁻¹‖ := product_bound
    _ ≤ (1 / nu) * budget * (1 / mu) := by
      gcongr
    _ = budget / (mu * nu) := by field_simp

/-- The quadratic part of the material tide has four explicit change terms.
This algebraic bound is independent of positivity and applies to any inverse
matrices supplied later. -/
theorem material_quadratic_change_norm_le
    (base change oldInverse newInverse : Square dimension) :
    ‖(base + change).transpose * newInverse * (base + change) -
        base.transpose * oldInverse * base‖ ≤
      (2 * ‖base‖ * ‖change‖ + ‖change‖ ^ 2) * ‖newInverse‖ +
        ‖base‖ ^ 2 * ‖newInverse - oldInverse‖ := by
  have identity :
      (base + change).transpose * newInverse * (base + change) -
          base.transpose * oldInverse * base =
        base.transpose * newInverse * change +
        change.transpose * newInverse * base +
        change.transpose * newInverse * change +
        base.transpose * (newInverse - oldInverse) * base := by
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    noncomm_ring
  rw [identity]
  have h1 := triple_product_norm_le base.transpose newInverse change
  have h2 := triple_product_norm_le change.transpose newInverse base
  have h3 := triple_product_norm_le change.transpose newInverse change
  have h4 := triple_product_norm_le base.transpose
    (newInverse - oldInverse) base
  have base_transpose_norm : ‖base.transpose‖ = ‖base‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose base
  have change_transpose_norm : ‖change.transpose‖ = ‖change‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose change
  rw [base_transpose_norm] at h1 h4
  rw [change_transpose_norm] at h2 h3
  have triangle :
      ‖base.transpose * newInverse * change +
          change.transpose * newInverse * base +
          change.transpose * newInverse * change +
          base.transpose * (newInverse - oldInverse) * base‖ ≤
        ‖base.transpose * newInverse * change‖ +
        ‖change.transpose * newInverse * base‖ +
        ‖change.transpose * newInverse * change‖ +
        ‖base.transpose * (newInverse - oldInverse) * base‖ := by
    calc
      _ ≤ ‖base.transpose * newInverse * change +
            change.transpose * newInverse * base +
            change.transpose * newInverse * change‖ +
            ‖base.transpose * (newInverse - oldInverse) * base‖ := norm_add_le _ _
      _ ≤ (‖base.transpose * newInverse * change‖ +
            ‖change.transpose * newInverse * base‖) +
            ‖change.transpose * newInverse * change‖ +
            ‖base.transpose * (newInverse - oldInverse) * base‖ := by
        gcongr
        exact (norm_add_le _ _).trans (by
          gcongr
          exact norm_add_le _ _)
  calc
    _ ≤ ‖base.transpose * newInverse * change‖ +
        ‖change.transpose * newInverse * base‖ +
        ‖change.transpose * newInverse * change‖ +
        ‖base.transpose * (newInverse - oldInverse) * base‖ := triangle
    _ ≤ ‖base‖ * ‖newInverse‖ * ‖change‖ +
        ‖change‖ * ‖newInverse‖ * ‖base‖ +
        ‖change‖ * ‖newInverse‖ * ‖change‖ +
        ‖base‖ * ‖newInverse - oldInverse‖ * ‖base‖ := by
      gcongr
    _ = (2 * ‖base‖ * ‖change‖ + ‖change‖ ^ 2) * ‖newInverse‖ +
        ‖base‖ ^ 2 * ‖newInverse - oldInverse‖ := by ring

/-- The simultaneous material-form difference reduces to the quadratic
change and the linear second-derivative error. -/
theorem material_tidal_form_difference_eq
    (derivative second skew derivativeError secondError skewError
      oldInverse newInverse : Square dimension)
    (derivative_symmetric : derivative.transpose = derivative)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (skew_antisymmetric : skew.transpose = -skew)
    (skew_error_antisymmetric : skewError.transpose = -skewError) :
    materialTidalForm newInverse (derivative + derivativeError)
        (second + secondError) (skew + skewError) -
      materialTidalForm oldInverse derivative second skew =
      (1 / 4 : ℝ) •
        (((derivative + skew) + (derivativeError + skewError)).transpose *
            newInverse * ((derivative + skew) + (derivativeError + skewError)) -
          (derivative + skew).transpose * oldInverse * (derivative + skew)) -
        (1 / 2 : ℝ) • secondError := by
  have base_minus : derivative - skew = (derivative + skew).transpose := by
    rw [Matrix.transpose_add, derivative_symmetric, skew_antisymmetric]
    abel
  have changed_minus :
      (derivative + derivativeError) - (skew + skewError) =
        ((derivative + skew) + (derivativeError + skewError)).transpose := by
    simp only [Matrix.transpose_add, derivative_symmetric,
      derivative_error_symmetric, skew_antisymmetric,
      skew_error_antisymmetric]
    abel
  have changed_plus :
      (derivative + derivativeError) + (skew + skewError) =
        (derivative + skew) + (derivativeError + skewError) := by abel
  simp only [materialTidalForm, base_minus, changed_minus, changed_plus,
    smul_sub]
  module

/-- The unbudgeted material-form estimate makes the separate contributions
of the combined first-derivative/skew error, inverse error, and second
derivative error visible. -/
theorem material_tidal_form_difference_norm_le
    (derivative second skew derivativeError secondError skewError
      oldInverse newInverse : Square dimension)
    (derivative_symmetric : derivative.transpose = derivative)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (skew_antisymmetric : skew.transpose = -skew)
    (skew_error_antisymmetric : skewError.transpose = -skewError) :
    ‖materialTidalForm newInverse (derivative + derivativeError)
        (second + secondError) (skew + skewError) -
      materialTidalForm oldInverse derivative second skew‖ ≤
      (1 / 4 : ℝ) *
        ((2 * ‖derivative + skew‖ * ‖derivativeError + skewError‖ +
          ‖derivativeError + skewError‖ ^ 2) * ‖newInverse‖ +
          ‖derivative + skew‖ ^ 2 * ‖newInverse - oldInverse‖) +
        (1 / 2 : ℝ) * ‖secondError‖ := by
  rw [material_tidal_form_difference_eq derivative second skew
    derivativeError secondError skewError oldInverse newInverse
    derivative_symmetric derivative_error_symmetric
    skew_antisymmetric skew_error_antisymmetric]
  let base := derivative + skew
  let change := derivativeError + skewError
  let quadratic := (base + change).transpose * newInverse * (base + change) -
    base.transpose * oldInverse * base
  change ‖(1 / 4 : ℝ) • quadratic - (1 / 2 : ℝ) • secondError‖ ≤
    (1 / 4 : ℝ) *
      ((2 * ‖base‖ * ‖change‖ + ‖change‖ ^ 2) * ‖newInverse‖ +
        ‖base‖ ^ 2 * ‖newInverse - oldInverse‖) +
      (1 / 2 : ℝ) * ‖secondError‖
  have qbound := material_quadratic_change_norm_le
    base change oldInverse newInverse
  calc
    ‖(1 / 4 : ℝ) • quadratic - (1 / 2 : ℝ) • secondError‖ ≤
      ‖(1 / 4 : ℝ) • quadratic‖ + ‖(1 / 2 : ℝ) • secondError‖ :=
        norm_sub_le _ _
    _ = (1 / 4 : ℝ) * ‖quadratic‖ + (1 / 2 : ℝ) * ‖secondError‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
      norm_num
    _ ≤ (1 / 4 : ℝ) *
        ((2 * ‖base‖ * ‖change‖ + ‖change‖ ^ 2) * ‖newInverse‖ +
          ‖base‖ ^ 2 * ‖newInverse - oldInverse‖) +
        (1 / 2 : ℝ) * ‖secondError‖ := by
      gcongr

/-- The source's complete material-form bound `d_B` follows from the four
simultaneous data budgets, using the actual least Gram eigenvalue. -/
theorem simultaneous_material_form_difference_norm_le
    [NeZero dimension]
    (gram derivative second skew gramError derivativeError secondError skewError :
      Square dimension)
    (gram_positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (skew_antisymmetric : skew.transpose = -skew)
    (skew_error_antisymmetric : skewError.transpose = -skewError)
    (gram_error_symmetric : gramError.transpose = gramError)
    (gramBudget derivativeBudget secondBudget skewBudget : ℝ)
    (gram_bound : ‖gramError‖ ≤ gramBudget)
    (derivative_bound : ‖derivativeError‖ ≤ derivativeBudget)
    (second_bound : ‖secondError‖ ≤ secondBudget)
    (skew_bound : ‖skewError‖ ≤ skewBudget)
    (gram_budget_lt : gramBudget < gramLeastEigenvalue gram gram_positive) :
    ‖materialTidalForm (gram + gramError)⁻¹
        (derivative + derivativeError) (second + secondError) (skew + skewError) -
      materialTidalForm gram⁻¹ derivative second skew‖ ≤
      (1 / 4 : ℝ) *
        ((2 * ‖derivative + skew‖ * (derivativeBudget + skewBudget) +
            (derivativeBudget + skewBudget) ^ 2) /
          (gramLeastEigenvalue gram gram_positive - gramBudget) +
          ‖derivative + skew‖ ^ 2 * gramBudget /
            (gramLeastEigenvalue gram gram_positive *
              (gramLeastEigenvalue gram gram_positive - gramBudget))) +
        secondBudget / 2 := by
  let mu := gramLeastEigenvalue gram gram_positive
  let nu := mu - gramBudget
  let a := ‖derivative + skew‖
  let eta := derivativeBudget + skewBudget
  have perturbed : (gram + gramError).PosDef :=
    gram_posDef_of_norm_error_lt_least_eigenvalue
      gram gramError gram_positive gram_error_symmetric
      gramBudget gram_bound gram_budget_lt
  have nu_positive : 0 < nu := by dsimp [nu, mu]; linarith
  have mu_positive : 0 < mu := gram_least_eigenvalue_positive gram gram_positive
  have eta_bound : ‖derivativeError + skewError‖ ≤ eta := by
    exact (norm_add_le _ _).trans (add_le_add derivative_bound skew_bound)
  have eta_nonneg : 0 ≤ eta := (norm_nonneg _).trans eta_bound
  have inverse_bound : ‖(gram + gramError)⁻¹‖ ≤ 1 / nu :=
    perturbed_gram_inverse_norm_le gram gramError gram_positive perturbed
      gramBudget gram_bound gram_budget_lt
  have inverse_difference_bound :
      ‖(gram + gramError)⁻¹ - gram⁻¹‖ ≤ gramBudget / (mu * nu) :=
    perturbed_gram_inverse_difference_norm_le gram gramError gram_positive
      perturbed gramBudget gram_bound gram_budget_lt
  have preliminary := material_tidal_form_difference_norm_le
    derivative second skew derivativeError secondError skewError
    gram⁻¹ (gram + gramError)⁻¹ derivative_symmetric
    derivative_error_symmetric skew_antisymmetric skew_error_antisymmetric
  calc
    ‖materialTidalForm (gram + gramError)⁻¹
        (derivative + derivativeError) (second + secondError) (skew + skewError) -
      materialTidalForm gram⁻¹ derivative second skew‖ ≤
        (1 / 4 : ℝ) *
          ((2 * a * ‖derivativeError + skewError‖ +
            ‖derivativeError + skewError‖ ^ 2) * ‖(gram + gramError)⁻¹‖ +
            a ^ 2 * ‖(gram + gramError)⁻¹ - gram⁻¹‖) +
          (1 / 2 : ℝ) * ‖secondError‖ := preliminary
    _ ≤ (1 / 4 : ℝ) *
        ((2 * a * eta + eta ^ 2) * (1 / nu) +
          a ^ 2 * (gramBudget / (mu * nu))) +
        (1 / 2 : ℝ) * secondBudget := by
      gcongr
    _ = (1 / 4 : ℝ) *
        ((2 * ‖derivative + skew‖ * (derivativeBudget + skewBudget) +
            (derivativeBudget + skewBudget) ^ 2) /
          (gramLeastEigenvalue gram gram_positive - gramBudget) +
          ‖derivative + skew‖ ^ 2 * gramBudget /
            (gramLeastEigenvalue gram gram_positive *
              (gramLeastEigenvalue gram gram_positive - gramBudget))) +
        secondBudget / 2 := by
      dsimp [a, eta, mu, nu]
      ring

/-- Changing the whitening matrix and the symmetric material matrix
produces the three terms used in the source's final spectral estimate. -/
theorem whitened_material_change_norm_le
    (oldRoot newRoot oldMaterial newMaterial : Square dimension) :
    ‖newRoot * newMaterial * newRoot -
        oldRoot * oldMaterial * oldRoot‖ ≤
      ‖newRoot‖ ^ 2 * ‖newMaterial - oldMaterial‖ +
        ‖oldMaterial‖ * ‖newRoot - oldRoot‖ *
          (‖newRoot‖ + ‖oldRoot‖) := by
  have identity :
      newRoot * newMaterial * newRoot - oldRoot * oldMaterial * oldRoot =
        newRoot * (newMaterial - oldMaterial) * newRoot +
        (newRoot - oldRoot) * oldMaterial * newRoot +
        oldRoot * oldMaterial * (newRoot - oldRoot) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    noncomm_ring
  rw [identity]
  have h1 := triple_product_norm_le newRoot
    (newMaterial - oldMaterial) newRoot
  have h2 := triple_product_norm_le (newRoot - oldRoot)
    oldMaterial newRoot
  have h3 := triple_product_norm_le oldRoot
    oldMaterial (newRoot - oldRoot)
  have triangle :
      ‖newRoot * (newMaterial - oldMaterial) * newRoot +
          (newRoot - oldRoot) * oldMaterial * newRoot +
          oldRoot * oldMaterial * (newRoot - oldRoot)‖ ≤
        ‖newRoot * (newMaterial - oldMaterial) * newRoot‖ +
        ‖(newRoot - oldRoot) * oldMaterial * newRoot‖ +
        ‖oldRoot * oldMaterial * (newRoot - oldRoot)‖ := by
    exact (norm_add_le _ _).trans (by
      gcongr
      exact norm_add_le _ _)
  calc
    _ ≤ ‖newRoot * (newMaterial - oldMaterial) * newRoot‖ +
        ‖(newRoot - oldRoot) * oldMaterial * newRoot‖ +
        ‖oldRoot * oldMaterial * (newRoot - oldRoot)‖ := triangle
    _ ≤ ‖newRoot‖ * ‖newMaterial - oldMaterial‖ * ‖newRoot‖ +
        ‖newRoot - oldRoot‖ * ‖oldMaterial‖ * ‖newRoot‖ +
        ‖oldRoot‖ * ‖oldMaterial‖ * ‖newRoot - oldRoot‖ := by
      gcongr
    _ = ‖newRoot‖ ^ 2 * ‖newMaterial - oldMaterial‖ +
        ‖oldMaterial‖ * ‖newRoot - oldRoot‖ *
          (‖newRoot‖ + ‖oldRoot‖) := by ring

/-- Once the inverse-root change has a certified bound, the source's
whitened-matrix budget follows. The inverse-root estimate is deliberately
an explicit premise until its Sylvester proof is formalized. -/
theorem whitened_material_budget_norm_le
    (oldRoot newRoot oldMaterial newMaterial : Square dimension)
    (mu nu materialBudget rootBudget : ℝ)
    (nu_positive : 0 < nu)
    (material_bound : ‖newMaterial - oldMaterial‖ ≤ materialBudget)
    (root_difference_bound : ‖newRoot - oldRoot‖ ≤ rootBudget)
    (new_root_square_bound : ‖newRoot‖ ^ 2 ≤ 1 / nu)
    (old_root_bound : ‖oldRoot‖ ≤ 1 / Real.sqrt mu)
    (new_root_bound : ‖newRoot‖ ≤ 1 / Real.sqrt nu) :
    ‖newRoot * newMaterial * newRoot -
        oldRoot * oldMaterial * oldRoot‖ ≤
      materialBudget / nu +
        ‖oldMaterial‖ * rootBudget *
          (1 / Real.sqrt mu + 1 / Real.sqrt nu) := by
  have material_nonneg : 0 ≤ materialBudget :=
    (norm_nonneg _).trans material_bound
  have root_nonneg : 0 ≤ rootBudget :=
    (norm_nonneg _).trans root_difference_bound
  have reciprocal_nonneg : 0 ≤ 1 / nu := by positivity
  have roots_bound :
      ‖newRoot‖ + ‖oldRoot‖ ≤
        1 / Real.sqrt nu + 1 / Real.sqrt mu :=
    add_le_add new_root_bound old_root_bound
  calc
    ‖newRoot * newMaterial * newRoot -
        oldRoot * oldMaterial * oldRoot‖ ≤
      ‖newRoot‖ ^ 2 * ‖newMaterial - oldMaterial‖ +
        ‖oldMaterial‖ * ‖newRoot - oldRoot‖ *
          (‖newRoot‖ + ‖oldRoot‖) :=
        whitened_material_change_norm_le _ _ _ _
    _ ≤ (1 / nu) * materialBudget +
        ‖oldMaterial‖ * rootBudget *
          (1 / Real.sqrt nu + 1 / Real.sqrt mu) := by
      gcongr
    _ = materialBudget / nu +
        ‖oldMaterial‖ * rootBudget *
          (1 / Real.sqrt mu + 1 / Real.sqrt nu) := by ring

/-- The inverse-root operator norm is controlled by any positive lower
bound for the Gram spectrum. -/
theorem inverse_root_norm_le_reciprocal_sqrt
    (gram : Square dimension) (positive : gram.PosDef)
    (lower : ℝ) (lower_positive : 0 < lower)
    (inverse_bound : ‖gram⁻¹‖ ≤ 1 / lower) :
    ‖positiveGramInverseSqrt gram‖ ≤ 1 / Real.sqrt lower := by
  have root_positive : 0 < Real.sqrt lower := Real.sqrt_pos.2 lower_positive
  have square_identity : (1 / Real.sqrt lower) ^ 2 = 1 / lower := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt lower_positive)]
  have square_bound : ‖positiveGramInverseSqrt gram‖ ^ 2 ≤
      (1 / Real.sqrt lower) ^ 2 := by
    rw [square_identity, inverse_root_norm_sq_eq_inverse_norm gram positive]
    exact inverse_bound
  nlinarith [norm_nonneg (positiveGramInverseSqrt gram),
    one_div_pos.mpr root_positive]

/-- The source's $d_B$ expression, with μ fixed to the actual least Gram
eigenvalue. -/
noncomputable def jointMaterialBudget [NeZero dimension]
    (gram derivative skew : Square dimension) (positive : gram.PosDef)
    (gramBudget derivativeBudget secondBudget skewBudget : ℝ) : ℝ :=
  let mu := gramLeastEigenvalue gram positive
  let nu := mu - gramBudget
  let a := ‖derivative + skew‖
  let eta := derivativeBudget + skewBudget
  (1 / 4 : ℝ) * ((2 * a * eta + eta ^ 2) / nu +
    a ^ 2 * gramBudget / (mu * nu)) + secondBudget / 2

/-- The source's $d_J$ inverse-root budget. Its validity is the remaining
functional-calculus obligation, not an axiom of the proof package. -/
noncomputable def jointInverseRootBudget [NeZero dimension]
    (gram : Square dimension) (positive : gram.PosDef)
    (gramBudget : ℝ) : ℝ :=
  let mu := gramLeastEigenvalue gram positive
  let nu := mu - gramBudget
  gramBudget /
    (Real.sqrt mu * Real.sqrt nu * (Real.sqrt mu + Real.sqrt nu))

/-- The difference of the two positive Gram square roots satisfies the
Sylvester equation displayed in the manuscript. -/
theorem positive_gram_sqrt_sylvester_identity
    (gram error : Square dimension)
    (positive : gram.PosDef) (perturbed : (gram + error).PosDef) :
    let oldRoot := CFC.sqrt gram
    let newRoot := CFC.sqrt (gram + error)
    newRoot * (newRoot - oldRoot) + (newRoot - oldRoot) * oldRoot = error := by
  dsimp
  have old_square : CFC.sqrt gram * CFC.sqrt gram = gram := by
    simpa only [pow_two] using CFC.sq_sqrt gram positive.posSemidef.nonneg
  have new_square : CFC.sqrt (gram + error) * CFC.sqrt (gram + error) =
      gram + error := by
    simpa only [pow_two] using
      CFC.sq_sqrt (gram + error) perturbed.posSemidef.nonneg
  calc
    CFC.sqrt (gram + error) *
        (CFC.sqrt (gram + error) - CFC.sqrt gram) +
      (CFC.sqrt (gram + error) - CFC.sqrt gram) * CFC.sqrt gram =
        CFC.sqrt (gram + error) * CFC.sqrt (gram + error) -
          CFC.sqrt gram * CFC.sqrt gram := by noncomm_ring
    _ = error := by rw [new_square, old_square]; abel

/-- Every spectral value of the positive Gram square root is at least the
square root of the actual least Gram eigenvalue. -/
theorem positive_gram_sqrt_spectrum_lower
    [NeZero dimension] (gram : Square dimension) (positive : gram.PosDef)
    (value : ℝ) (member : value ∈ spectrum ℝ (CFC.sqrt gram)) :
    Real.sqrt (gramLeastEigenvalue gram positive) ≤ value := by
  have root_nonnegative : (CFC.sqrt gram).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg gram)
  have value_nonnegative : 0 ≤ value := by
    rw [root_nonnegative.isHermitian.spectrum_real_eq_range_eigenvalues] at member
    obtain ⟨i, rfl⟩ := member
    exact root_nonnegative.eigenvalues_nonneg i
  have squared_member : value ^ 2 ∈ spectrum ℝ gram := by
    have h := spectrum.pow_mem_pow (CFC.sqrt gram) 2 member
    rwa [CFC.sq_sqrt gram positive.posSemidef.nonneg] at h
  have mu_le_square := gram_least_eigenvalue_le_spectrum gram positive
    (value ^ 2) squared_member
  have mu_positive := gram_least_eigenvalue_positive gram positive
  have sqrt_nonnegative := Real.sqrt_nonneg (gramLeastEigenvalue gram positive)
  have sqrt_square := Real.sq_sqrt (le_of_lt mu_positive)
  nlinarith

/-- The positive Gram square root dominates its least spectral scalar in
the matrix Loewner order. -/
theorem positive_gram_sqrt_order_lower
    [NeZero dimension] (gram : Square dimension) (positive : gram.PosDef) :
    (algebraMap ℝ (Square dimension))
      (Real.sqrt (gramLeastEigenvalue gram positive)) ≤ CFC.sqrt gram := by
  apply (algebraMap_le_iff_le_spectrum (a := CFC.sqrt gram)
    (R := ℝ)).mpr
  intro value member
  exact positive_gram_sqrt_spectrum_lower gram positive value member

/-- The spectral lower bound holds for every real vector as a quadratic
inequality; this is the estimate used at an extremal eigenvector of the
Sylvester solution. -/
theorem positive_gram_sqrt_quadratic_lower
    [NeZero dimension] (gram : Square dimension) (positive : gram.PosDef)
    (vector : Fin dimension → ℝ) :
    Real.sqrt (gramLeastEigenvalue gram positive) *
        (star vector ⬝ᵥ vector) ≤
      star vector ⬝ᵥ (CFC.sqrt gram).mulVec vector := by
  have order_bound := positive_gram_sqrt_order_lower gram positive
  have nonnegative :
      (CFC.sqrt gram -
        (algebraMap ℝ (Square dimension))
          (Real.sqrt (gramLeastEigenvalue gram positive))).PosSemidef :=
    order_bound
  have h := nonnegative.dotProduct_mulVec_nonneg vector
  simp only [Matrix.sub_mulVec, dotProduct_sub,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h
  linarith

/-- At an eigenvector of a symmetric Sylvester solution, its quadratic form
reduces to the eigenvalue times the sum of the two coefficient forms. -/
theorem symmetric_sylvester_eigenvector_quadratic
    (left right solution : Square dimension)
    (solution_symmetric : solution.transpose = solution)
    (vector : Fin dimension → ℝ) (value : ℝ)
    (eigenvector : solution.mulVec vector = value • vector) :
    vector ⬝ᵥ (left * solution + solution * right).mulVec vector =
      value * (vector ⬝ᵥ left.mulVec vector +
        vector ⬝ᵥ right.mulVec vector) := by
  have solution_symm : solution.IsSymm := solution_symmetric
  have commuted : vector ⬝ᵥ solution.mulVec (right.mulVec vector) =
      (right.mulVec vector) ⬝ᵥ solution.mulVec vector := by
    exact solution_symm.dotProduct_mulVec_comm
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add]
  rw [commuted, eigenvector, Matrix.mulVec_smul, dotProduct_smul,
    dotProduct_smul]
  simp only [smul_eq_mul, dotProduct_comm]
  ring

/-- A unit vector's real quadratic form is bounded by the Euclidean
operator norm of the matrix, whether or not the matrix is symmetric. -/
theorem unit_matrix_quadratic_abs_le_norm
    (matrix : Square dimension) (vector : EuclideanSpace ℝ (Fin dimension))
    (unit : ‖vector‖ = 1) :
    |vector.ofLp ⬝ᵥ matrix.mulVec vector.ofLp| ≤ ‖matrix‖ := by
  have inner_bound := abs_real_inner_le_norm vector
    (((Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix) vector)
  rw [Matrix.inner_toEuclideanCLM] at inner_bound
  have operator_bound :=
    ((Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix).le_opNorm vector
  rw [← Matrix.cstar_norm_def] at operator_bound
  calc
    |vector.ofLp ⬝ᵥ matrix.mulVec vector.ofLp| ≤
        ‖vector‖ *
          ‖((Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix) vector‖ :=
        inner_bound
    _ ≤ ‖vector‖ * (‖matrix‖ * ‖vector‖) := by gcongr
    _ = ‖matrix‖ := by rw [unit]; ring

/-- A real symmetric matrix attains its Euclidean operator norm in absolute
value at a unit eigenvector. -/
theorem symmetric_matrix_extremal_unit_eigenvector
    [NeZero dimension] (matrix : Square dimension)
    (symmetric : matrix.transpose = matrix) :
    ∃ (vector : EuclideanSpace ℝ (Fin dimension)) (value : ℝ),
      ‖vector‖ = 1 ∧
        matrix.mulVec vector.ofLp = value • vector.ofLp ∧
        |value| = ‖matrix‖ := by
  classical
  have hermitian : matrix.IsHermitian := by
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using symmetric
  have selfAdjoint : IsSelfAdjoint matrix :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp hermitian
  let op := (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix
  have op_selfAdjoint : IsSelfAdjoint op :=
    selfAdjoint.map (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ))
  have spectrum_nonempty : (spectrum ℝ op).Nonempty := by
    let i : Fin dimension := Classical.choice inferInstance
    rw [show spectrum ℝ op = spectrum ℝ matrix from
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix]
    exact ⟨hermitian.eigenvalues i, hermitian.eigenvalues_mem_spectrum_real i⟩
  have extremal_op := Real.spectralRadius_mem_spectrum_or spectrum_nonempty
  rw [ContinuousLinearMap.spectralRadius_eq_nnnorm op op_selfAdjoint] at extremal_op
  have hNorm : (↑‖op‖₊ : ENNReal).toReal = ‖matrix‖ := by
    simp [Matrix.cstar_norm_def, op]
  rw [hNorm] at extremal_op
  have extremal : ‖matrix‖ ∈ spectrum ℝ matrix ∨
      -‖matrix‖ ∈ spectrum ℝ matrix := by
    simpa only [show spectrum ℝ op = spectrum ℝ matrix from
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) matrix]
      using extremal_op
  rcases extremal with member | member
  · rw [hermitian.spectrum_real_eq_range_eigenvalues] at member
    obtain ⟨i, hi⟩ := member
    refine ⟨hermitian.eigenvectorBasis i, hermitian.eigenvalues i,
      hermitian.eigenvectorBasis.orthonormal.1 i,
      hermitian.mulVec_eigenvectorBasis i, ?_⟩
    simpa [hi] using (abs_of_nonneg (norm_nonneg matrix))
  · rw [hermitian.spectrum_real_eq_range_eigenvalues] at member
    obtain ⟨i, hi⟩ := member
    refine ⟨hermitian.eigenvectorBasis i, hermitian.eigenvalues i,
      hermitian.eigenvectorBasis.orthonormal.1 i,
      hermitian.mulVec_eigenvectorBasis i, ?_⟩
    simpa [hi] using (abs_neg (‖matrix‖ : ℝ))

/-- The sharp square-root perturbation bound follows from an extremal
eigenvector of the symmetric Sylvester solution. -/
theorem positive_gram_sqrt_difference_norm_le
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef) :
    ‖CFC.sqrt (gram + error) - CFC.sqrt gram‖ ≤
      ‖error‖ /
        (Real.sqrt (gramLeastEigenvalue gram positive) +
          Real.sqrt (gramLeastEigenvalue (gram + error) perturbed)) := by
  let oldRoot := CFC.sqrt gram
  let newRoot := CFC.sqrt (gram + error)
  let delta := newRoot - oldRoot
  have old_symmetric : oldRoot.transpose = oldRoot := by
    have h : IsSelfAdjoint oldRoot := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg gram)
    have hh := Matrix.isHermitian_iff_isSelfAdjoint.mpr h
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have new_symmetric : newRoot.transpose = newRoot := by
    have h : IsSelfAdjoint newRoot :=
      IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (gram + error))
    have hh := Matrix.isHermitian_iff_isSelfAdjoint.mpr h
    simpa only [Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have delta_symmetric : delta.transpose = delta := by
    simp [delta, Matrix.transpose_sub, old_symmetric, new_symmetric]
  obtain ⟨v, lambda, unit, eigenvector, lambda_abs⟩ :=
    symmetric_matrix_extremal_unit_eigenvector delta delta_symmetric
  have star_v : star v.ofLp = v.ofLp := by ext i; simp
  have dot_one : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h := EuclideanSpace.inner_eq_star_dotProduct v v
    rw [star_v] at h
    rw [real_inner_self_eq_norm_sq, unit] at h
    simpa only [one_pow, dotProduct_comm] using h.symm
  have old_lower := positive_gram_sqrt_quadratic_lower gram positive v.ofLp
  have new_lower := positive_gram_sqrt_quadratic_lower
    (gram + error) perturbed v.ofLp
  rw [star_v, dot_one, mul_one] at old_lower new_lower
  have identity : newRoot * delta + delta * oldRoot = error :=
    positive_gram_sqrt_sylvester_identity gram error positive perturbed
  have hQuadratic := symmetric_sylvester_eigenvector_quadratic
    newRoot oldRoot delta delta_symmetric v.ofLp lambda eigenvector
  rw [identity] at hQuadratic
  have sum_nonnegative :
      0 ≤ v.ofLp ⬝ᵥ newRoot.mulVec v.ofLp +
        v.ofLp ⬝ᵥ oldRoot.mulVec v.ofLp := by
    have hn := Real.sqrt_nonneg (gramLeastEigenvalue (gram + error) perturbed)
    have ho := Real.sqrt_nonneg (gramLeastEigenvalue gram positive)
    linarith
  have hAbs := unit_matrix_quadratic_abs_le_norm error v unit
  rw [hQuadratic, abs_mul, abs_of_nonneg sum_nonnegative, lambda_abs] at hAbs
  have hProd : ‖delta‖ *
      (Real.sqrt (gramLeastEigenvalue gram positive) +
        Real.sqrt (gramLeastEigenvalue (gram + error) perturbed)) ≤ ‖error‖ := by
    have hNorm := norm_nonneg delta
    nlinarith [mul_nonneg hNorm (sub_nonneg.mpr old_lower),
      mul_nonneg hNorm (sub_nonneg.mpr new_lower)]
  have denominator_positive :
      0 < Real.sqrt (gramLeastEigenvalue gram positive) +
        Real.sqrt (gramLeastEigenvalue (gram + error) perturbed) := by
    have ho := Real.sqrt_pos.mpr (gram_least_eigenvalue_positive gram positive)
    have hn := Real.sqrt_pos.mpr
      (gram_least_eigenvalue_positive (gram + error) perturbed)
    linarith
  exact (le_div_iff₀ denominator_positive).mpr hProd

/-- The sharp square-root bound with the manuscript's known Gram error
budget in place of the actual perturbed least eigenvalue. -/
theorem positive_gram_sqrt_difference_norm_le_budget
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive) :
    ‖CFC.sqrt (gram + error) - CFC.sqrt gram‖ ≤
      budget /
        (Real.sqrt (gramLeastEigenvalue gram positive) +
          Real.sqrt (gramLeastEigenvalue gram positive - budget)) := by
  let mu := gramLeastEigenvalue gram positive
  let nu := mu - budget
  let newMu := gramLeastEigenvalue (gram + error) perturbed
  have newMu_lower : nu ≤ newMu := by
    apply Finset.le_min'
      (Finset.univ.image perturbed.isHermitian.eigenvalues) (by simp)
    intro value member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    exact perturbed_gram_eigenvalues_ge gram error positive perturbed
      budget error_bound i
  have denominator_lower : Real.sqrt mu + Real.sqrt nu ≤
      Real.sqrt mu + Real.sqrt newMu := by
    gcongr
  have denominator_positive : 0 < Real.sqrt mu + Real.sqrt nu := by
    have hmu := gram_least_eigenvalue_positive gram positive
    have hnu : 0 < nu := by dsimp [nu, mu]; linarith
    have hmu_root := Real.sqrt_pos.mpr hmu
    have hnu_root := Real.sqrt_pos.mpr hnu
    linarith
  have budget_nonnegative : 0 ≤ budget := (norm_nonneg error).trans error_bound
  calc
    ‖CFC.sqrt (gram + error) - CFC.sqrt gram‖ ≤
        ‖error‖ / (Real.sqrt mu + Real.sqrt newMu) :=
      positive_gram_sqrt_difference_norm_le gram error positive perturbed
    _ ≤ budget / (Real.sqrt mu + Real.sqrt newMu) :=
      div_le_div_of_nonneg_right error_bound
        (le_of_lt (lt_of_lt_of_le denominator_positive denominator_lower))
    _ ≤ budget / (Real.sqrt mu + Real.sqrt nu) :=
      div_le_div_of_nonneg_left budget_nonnegative denominator_positive
        denominator_lower

/-- The inverse-root budget follows algebraically once the square-root
Sylvester norm estimate is available. -/
theorem inverse_root_difference_norm_le_of_sqrt_difference
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive)
    (sqrt_difference_bound :
      ‖CFC.sqrt (gram + error) - CFC.sqrt gram‖ ≤
        budget /
          (Real.sqrt (gramLeastEigenvalue gram positive) +
            Real.sqrt (gramLeastEigenvalue gram positive - budget))) :
    ‖positiveGramInverseSqrt (gram + error) -
        positiveGramInverseSqrt gram‖ ≤
      jointInverseRootBudget gram positive budget := by
  let mu := gramLeastEigenvalue gram positive
  let nu := mu - budget
  let oldRoot := CFC.sqrt gram
  let newRoot := CFC.sqrt (gram + error)
  have mu_positive : 0 < mu := gram_least_eigenvalue_positive gram positive
  have nu_positive : 0 < nu := by dsimp [nu, mu]; linarith
  have budget_nonneg : 0 ≤ budget := (norm_nonneg error).trans error_bound
  have sqrt_mu_positive : 0 < Real.sqrt mu := Real.sqrt_pos.2 mu_positive
  have sqrt_nu_positive : 0 < Real.sqrt nu := Real.sqrt_pos.2 nu_positive
  have oldRoot_unit : IsUnit oldRoot :=
    (CFC.isUnit_sqrt_iff gram positive.posSemidef.nonneg).mpr positive.isUnit
  have newRoot_unit : IsUnit newRoot :=
    (CFC.isUnit_sqrt_iff (gram + error) perturbed.posSemidef.nonneg).mpr
      perturbed.isUnit
  obtain ⟨_, _, _, _, old_inverse_root⟩ :=
    positive_gram_inverse_sqrt_data gram positive
  obtain ⟨_, _, _, _, new_inverse_root⟩ :=
    positive_gram_inverse_sqrt_data (gram + error) perturbed
  have old_inverse_bound : ‖gram⁻¹‖ ≤ 1 / mu :=
    gram_inverse_norm_le_reciprocal_least_eigenvalue gram positive
  have new_inverse_bound : ‖(gram + error)⁻¹‖ ≤ 1 / nu :=
    perturbed_gram_inverse_norm_le gram error positive perturbed
      budget error_bound budget_lt
  have old_root_bound : ‖oldRoot⁻¹‖ ≤ 1 / Real.sqrt mu := by
    rw [old_inverse_root]
    exact inverse_root_norm_le_reciprocal_sqrt gram positive mu
      mu_positive old_inverse_bound
  have new_root_bound : ‖newRoot⁻¹‖ ≤ 1 / Real.sqrt nu := by
    rw [new_inverse_root]
    exact inverse_root_norm_le_reciprocal_sqrt (gram + error) perturbed nu
      nu_positive new_inverse_bound
  have identity : newRoot⁻¹ - oldRoot⁻¹ =
      newRoot⁻¹ * (oldRoot - newRoot) * oldRoot⁻¹ := by
    exact Matrix.inv_sub_inv (iff_of_true newRoot_unit oldRoot_unit)
  rw [← old_inverse_root, ← new_inverse_root, identity]
  have product_bound := triple_product_norm_le
    newRoot⁻¹ (oldRoot - newRoot) oldRoot⁻¹
  have change_bound : ‖oldRoot - newRoot‖ ≤
      budget / (Real.sqrt mu + Real.sqrt nu) := by
    rw [norm_sub_rev]
    exact sqrt_difference_bound
  calc
    ‖newRoot⁻¹ * (oldRoot - newRoot) * oldRoot⁻¹‖ ≤
        ‖newRoot⁻¹‖ * ‖oldRoot - newRoot‖ * ‖oldRoot⁻¹‖ :=
      product_bound
    _ ≤ (1 / Real.sqrt nu) *
        (budget / (Real.sqrt mu + Real.sqrt nu)) *
          (1 / Real.sqrt mu) := by
      gcongr
    _ = jointInverseRootBudget gram positive budget := by
      change (1 / Real.sqrt nu) *
        (budget / (Real.sqrt mu + Real.sqrt nu)) *
          (1 / Real.sqrt mu) =
        budget / (Real.sqrt mu * Real.sqrt nu *
          (Real.sqrt mu + Real.sqrt nu))
      field_simp

/-- The manuscript's inverse-root perturbation estimate, with the
Sylvester bound discharged by the checked square-root argument. -/
theorem inverse_root_difference_norm_le
    [NeZero dimension]
    (gram error : Square dimension) (positive : gram.PosDef)
    (perturbed : (gram + error).PosDef)
    (budget : ℝ) (error_bound : ‖error‖ ≤ budget)
    (budget_lt : budget < gramLeastEigenvalue gram positive) :
    ‖positiveGramInverseSqrt (gram + error) -
        positiveGramInverseSqrt gram‖ ≤
      jointInverseRootBudget gram positive budget := by
  exact inverse_root_difference_norm_le_of_sqrt_difference
    gram error positive perturbed budget error_bound budget_lt
    (positive_gram_sqrt_difference_norm_le_budget
      gram error positive perturbed budget error_bound budget_lt)

/-- All final spectral steps of Theorem 8.2 follow from its stated
inverse-root estimate. The bound is also retained as an explicit premise
for independent reuse. -/
theorem simultaneous_ordered_tidal_eigenvalues_le_of_inverse_root_bound
    [NeZero dimension]
    (gram derivative second skew gramError derivativeError secondError skewError :
      Square dimension)
    (gram_positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_antisymmetric : skew.transpose = -skew)
    (gram_error_symmetric : gramError.transpose = gramError)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (second_error_symmetric : secondError.transpose = secondError)
    (skew_error_antisymmetric : skewError.transpose = -skewError)
    (gramBudget derivativeBudget secondBudget skewBudget : ℝ)
    (gram_bound : ‖gramError‖ ≤ gramBudget)
    (derivative_bound : ‖derivativeError‖ ≤ derivativeBudget)
    (second_bound : ‖secondError‖ ≤ secondBudget)
    (skew_bound : ‖skewError‖ ≤ skewBudget)
    (gram_budget_lt : gramBudget < gramLeastEigenvalue gram gram_positive)
    (root_difference_bound :
      ‖positiveGramInverseSqrt (gram + gramError) -
          positiveGramInverseSqrt gram‖ ≤
        jointInverseRootBudget gram gram_positive gramBudget) :
    ∃ (base : (reconstructedTide gram derivative second skew).IsHermitian)
      (perturbed :
        (reconstructedTide (gram + gramError) (derivative + derivativeError)
          (second + secondError) (skew + skewError)).IsHermitian),
      ∀ i : Fin dimension,
        |perturbed.eigenvalues i - base.eigenvalues i| ≤
          jointMaterialBudget gram derivative skew gram_positive
            gramBudget derivativeBudget secondBudget skewBudget /
              (gramLeastEigenvalue gram gram_positive - gramBudget) +
          ‖materialTidalForm gram⁻¹ derivative second skew‖ *
            jointInverseRootBudget gram gram_positive gramBudget *
              (1 / Real.sqrt (gramLeastEigenvalue gram gram_positive) +
                1 / Real.sqrt
                  (gramLeastEigenvalue gram gram_positive - gramBudget)) := by
  let mu := gramLeastEigenvalue gram gram_positive
  let nu := mu - gramBudget
  let oldMaterial := materialTidalForm gram⁻¹ derivative second skew
  let newMaterial := materialTidalForm (gram + gramError)⁻¹
    (derivative + derivativeError) (second + secondError) (skew + skewError)
  let oldRoot := positiveGramInverseSqrt gram
  let newRoot := positiveGramInverseSqrt (gram + gramError)
  let dB := jointMaterialBudget gram derivative skew gram_positive
    gramBudget derivativeBudget secondBudget skewBudget
  let dJ := jointInverseRootBudget gram gram_positive gramBudget
  have perturbed_positive := gram_posDef_of_norm_error_lt_least_eigenvalue
    gram gramError gram_positive gram_error_symmetric
    gramBudget gram_bound gram_budget_lt
  have mu_positive : 0 < mu := gram_least_eigenvalue_positive gram gram_positive
  have nu_positive : 0 < nu := by dsimp [nu, mu]; linarith
  have new_inverse_bound : ‖(gram + gramError)⁻¹‖ ≤ 1 / nu :=
    perturbed_gram_inverse_norm_le gram gramError gram_positive
      perturbed_positive gramBudget gram_bound gram_budget_lt
  have old_root_bound : ‖oldRoot‖ ≤ 1 / Real.sqrt mu :=
    inverse_root_norm_le_reciprocal_sqrt gram gram_positive mu mu_positive
      (gram_inverse_norm_le_reciprocal_least_eigenvalue gram gram_positive)
  have new_root_bound : ‖newRoot‖ ≤ 1 / Real.sqrt nu :=
    inverse_root_norm_le_reciprocal_sqrt (gram + gramError)
      perturbed_positive nu nu_positive new_inverse_bound
  have new_root_square_bound : ‖newRoot‖ ^ 2 ≤ 1 / nu := by
    rw [inverse_root_norm_sq_eq_inverse_norm
      (gram + gramError) perturbed_positive]
    exact new_inverse_bound
  have material_bound : ‖newMaterial - oldMaterial‖ ≤ dB := by
    simpa only [newMaterial, oldMaterial, dB, jointMaterialBudget] using
      simultaneous_material_form_difference_norm_le
        gram derivative second skew gramError derivativeError secondError skewError
        gram_positive derivative_symmetric derivative_error_symmetric
        skew_antisymmetric skew_error_antisymmetric gram_error_symmetric
        gramBudget derivativeBudget secondBudget skewBudget
        gram_bound derivative_bound second_bound skew_bound gram_budget_lt
  have tide_bound :
      ‖reconstructedTide (gram + gramError) (derivative + derivativeError)
          (second + secondError) (skew + skewError) -
        reconstructedTide gram derivative second skew‖ ≤
        dB / nu + ‖oldMaterial‖ * dJ *
          (1 / Real.sqrt mu + 1 / Real.sqrt nu) := by
    change ‖newRoot * newMaterial * newRoot -
      oldRoot * oldMaterial * oldRoot‖ ≤ _
    exact whitened_material_budget_norm_le oldRoot newRoot oldMaterial
      newMaterial mu nu dB dJ nu_positive material_bound
      root_difference_bound new_root_square_bound old_root_bound new_root_bound
  have base := reconstructed_tide_hermitian_of_source gram derivative second
    skew gram_positive derivative_symmetric second_symmetric skew_antisymmetric
  have perturbed_derivative_symmetric :
      (derivative + derivativeError).transpose =
        derivative + derivativeError := by
    rw [Matrix.transpose_add, derivative_symmetric, derivative_error_symmetric]
  have perturbed_second_symmetric :
      (second + secondError).transpose = second + secondError := by
    rw [Matrix.transpose_add, second_symmetric, second_error_symmetric]
  have perturbed_skew_antisymmetric :
      (skew + skewError).transpose = -(skew + skewError) := by
    rw [Matrix.transpose_add, skew_antisymmetric, skew_error_antisymmetric]
    abel
  have perturbed := reconstructed_tide_hermitian_of_source
    (gram + gramError) (derivative + derivativeError)
    (second + secondError) (skew + skewError) perturbed_positive
    perturbed_derivative_symmetric perturbed_second_symmetric
    perturbed_skew_antisymmetric
  refine ⟨base, perturbed, fun i => ?_⟩
  exact (abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    _ _ perturbed base i).trans tide_bound

/-- PUB03 Theorem 8.2: simultaneous error budgets control every ordered
eigenvalue of the reconstructed tidal matrix. -/
theorem simultaneous_ordered_tidal_eigenvalues_le
    [NeZero dimension]
    (gram derivative second skew gramError derivativeError secondError skewError :
      Square dimension)
    (gram_positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_antisymmetric : skew.transpose = -skew)
    (gram_error_symmetric : gramError.transpose = gramError)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (second_error_symmetric : secondError.transpose = secondError)
    (skew_error_antisymmetric : skewError.transpose = -skewError)
    (gramBudget derivativeBudget secondBudget skewBudget : ℝ)
    (gram_bound : ‖gramError‖ ≤ gramBudget)
    (derivative_bound : ‖derivativeError‖ ≤ derivativeBudget)
    (second_bound : ‖secondError‖ ≤ secondBudget)
    (skew_bound : ‖skewError‖ ≤ skewBudget)
    (gram_budget_lt : gramBudget < gramLeastEigenvalue gram gram_positive) :
    ∃ (base : (reconstructedTide gram derivative second skew).IsHermitian)
      (perturbed :
        (reconstructedTide (gram + gramError) (derivative + derivativeError)
          (second + secondError) (skew + skewError)).IsHermitian),
      ∀ i : Fin dimension,
        |perturbed.eigenvalues i - base.eigenvalues i| ≤
          jointMaterialBudget gram derivative skew gram_positive
            gramBudget derivativeBudget secondBudget skewBudget /
              (gramLeastEigenvalue gram gram_positive - gramBudget) +
          ‖materialTidalForm gram⁻¹ derivative second skew‖ *
            jointInverseRootBudget gram gram_positive gramBudget *
              (1 / Real.sqrt (gramLeastEigenvalue gram gram_positive) +
                1 / Real.sqrt
                  (gramLeastEigenvalue gram gram_positive - gramBudget)) := by
  have perturbed_positive := gram_posDef_of_norm_error_lt_least_eigenvalue
    gram gramError gram_positive gram_error_symmetric
    gramBudget gram_bound gram_budget_lt
  exact simultaneous_ordered_tidal_eigenvalues_le_of_inverse_root_bound
    gram derivative second skew gramError derivativeError secondError skewError
    gram_positive derivative_symmetric second_symmetric skew_antisymmetric
    gram_error_symmetric derivative_error_symmetric second_error_symmetric
    skew_error_antisymmetric gramBudget derivativeBudget secondBudget skewBudget
    gram_bound derivative_bound second_bound skew_bound gram_budget_lt
    (inverse_root_difference_norm_le gram gramError gram_positive
      perturbed_positive gramBudget gram_bound gram_budget_lt)

/-- The displayed maximum form of PUB03 Theorem 8.2 follows from the
pointwise ordered-eigenvalue estimate. -/
theorem simultaneous_max_ordered_tidal_eigenvalue_error_le
    [NeZero dimension]
    (gram derivative second skew gramError derivativeError secondError skewError :
      Square dimension)
    (gram_positive : gram.PosDef)
    (derivative_symmetric : derivative.transpose = derivative)
    (second_symmetric : second.transpose = second)
    (skew_antisymmetric : skew.transpose = -skew)
    (gram_error_symmetric : gramError.transpose = gramError)
    (derivative_error_symmetric : derivativeError.transpose = derivativeError)
    (second_error_symmetric : secondError.transpose = secondError)
    (skew_error_antisymmetric : skewError.transpose = -skewError)
    (gramBudget derivativeBudget secondBudget skewBudget : ℝ)
    (gram_bound : ‖gramError‖ ≤ gramBudget)
    (derivative_bound : ‖derivativeError‖ ≤ derivativeBudget)
    (second_bound : ‖secondError‖ ≤ secondBudget)
    (skew_bound : ‖skewError‖ ≤ skewBudget)
    (gram_budget_lt : gramBudget < gramLeastEigenvalue gram gram_positive) :
    ∃ (base : (reconstructedTide gram derivative second skew).IsHermitian)
      (perturbed :
        (reconstructedTide (gram + gramError) (derivative + derivativeError)
          (second + secondError) (skew + skewError)).IsHermitian),
      (Finset.univ.image fun i : Fin dimension =>
        |perturbed.eigenvalues i - base.eigenvalues i|).max' (by simp) ≤
          jointMaterialBudget gram derivative skew gram_positive
            gramBudget derivativeBudget secondBudget skewBudget /
              (gramLeastEigenvalue gram gram_positive - gramBudget) +
          ‖materialTidalForm gram⁻¹ derivative second skew‖ *
            jointInverseRootBudget gram gram_positive gramBudget *
              (1 / Real.sqrt (gramLeastEigenvalue gram gram_positive) +
                1 / Real.sqrt
                  (gramLeastEigenvalue gram gram_positive - gramBudget)) := by
  obtain ⟨base, perturbed, pointwise⟩ :=
    simultaneous_ordered_tidal_eigenvalues_le
      gram derivative second skew gramError derivativeError secondError skewError
      gram_positive derivative_symmetric second_symmetric skew_antisymmetric
      gram_error_symmetric derivative_error_symmetric second_error_symmetric
      skew_error_antisymmetric gramBudget derivativeBudget secondBudget skewBudget
      gram_bound derivative_bound second_bound skew_bound gram_budget_lt
  refine ⟨base, perturbed, ?_⟩
  apply Finset.max'_le
  intro value member
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
  exact pointwise i

end Continuance.TidalReconstruction
