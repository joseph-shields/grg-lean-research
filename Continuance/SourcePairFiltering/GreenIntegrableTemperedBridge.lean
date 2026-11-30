import Continuance.SourcePairFiltering.GreenTemperedMatrixProjection
import Continuance.SourcePairFiltering.GreenTestLaplacian
import Continuance.SourcePairFiltering.GreenPointSourceCompetitor
import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# PUB04: integrable competitor entries as tempered distributions

An integrable real matrix entry needs no smoothness to define a tempered
distribution. This file identifies its action on the paper's real smooth
compact tests with the corresponding spatial integral.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev TD := 𝓢'(E3, ℂ)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
private abbrev CM := Matrix (Fin 240) (Fin 240) ℂ

def weightedComplexMatrix (D : E3 → RM) (φ : 𝓢(E3, ℂ)) (x : E3) : CM :=
  φ x • (D x).map Complex.ofRealHom

theorem weightedComplexMatrix_apply
    (D : E3 → RM) (φ : 𝓢(E3, ℂ)) (x : E3) (i j : Fin 240) :
    weightedComplexMatrix D φ x i j = φ x * (D x i j : ℂ) := by
  simp [weightedComplexMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

theorem root_complex_kinetic_eq_map (eta : ℝ) :
    rootComplexKinetic eta =
      (((1 : RM) + eta • rootGraphLaplacian).map Complex.ofRealHom) := by
  simp [rootComplexKinetic, rootComplexLaplacian, Matrix.map_add, Matrix.map_smul]

/-- A fixed finite matrix commutes with entrywise integration. -/
theorem matrix_mul_integral
    (A : CM) (F : E3 → CM)
    (hF : ∀ i j : Fin 240, Integrable (fun x : E3 => F x i j) volume)
    (i j : Fin 240) :
    (A * Matrix.of (fun r s => ∫ x : E3, F x r s)) i j =
      ∫ x : E3, (A * F x) i j := by
  simp only [Matrix.mul_apply]
  calc
    (∑ k : Fin 240, A i k * ∫ x : E3, F x k j) =
        ∑ k : Fin 240, ∫ x : E3, A i k * F x k j := by
          simp_rw [integral_const_mul]
    _ = ∫ x : E3, ∑ k : Fin 240, A i k * F x k j := by
      rw [integral_finsetSum]
      intro k _
      exact (hF k j).const_mul _

/-- An $L^1$ matrix entry remains integrable after multiplication by a Schwartz test. -/
private theorem schwartz_mul_entry_integrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    Integrable (fun x : E3 => φ x * (D x i j : ℂ)) volume := by
  have hb : ∀ᵐ x : E3 ∂volume,
      ‖φ x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) φ :=
    Filter.Eventually.of_forall (fun x => SchwartzMap.norm_le_seminorm ℝ φ x)
  convert (hD i j).bdd_smul ((SchwartzMap.seminorm ℝ 0 0) φ)
      φ.continuous.aestronglyMeasurable hb using 1

/-- Each entry stays integrable after fixed finite matrix multiplication. -/
theorem matrix_left_mul_integrable
    (A : CM) (F : E3 → CM)
    (hF : ∀ i j : Fin 240, Integrable (fun x : E3 => F x i j) volume)
    (i j : Fin 240) :
    Integrable (fun x : E3 => (A * F x) i j) volume := by
  simpa only [Matrix.mul_apply] using
    (integrable_finsetSum Finset.univ (fun k _ => (hF k j).const_mul (A i k)))

theorem matrix_weak_integrable
    (A B : CM) (F G : E3 → CM)
    (hF : ∀ i j : Fin 240, Integrable (fun x : E3 => F x i j) volume)
    (hG : ∀ i j : Fin 240, Integrable (fun x : E3 => G x i j) volume)
    (c : ℂ) (i j : Fin 240) :
    Integrable (fun x : E3 => (-(A * F x) + c • (B * G x)) i j) volume := by
  have hAF := matrix_left_mul_integrable A F hF i j
  have hBG := matrix_left_mul_integrable B G hG i j
  convert hAF.neg.add (hBG.const_mul c) using 1
  funext x
  simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]

/-- Finite matrix multiplication and the weak operator commute with integration. -/
theorem matrix_weak_integral
    (A B : CM) (F G : E3 → CM)
    (hF : ∀ i j : Fin 240, Integrable (fun x : E3 => F x i j) volume)
    (hG : ∀ i j : Fin 240, Integrable (fun x : E3 => G x i j) volume)
    (c : ℂ) (i j : Fin 240) :
    (-(A * Matrix.of (fun r s => ∫ x : E3, F x r s)) +
      c • (B * Matrix.of (fun r s => ∫ x : E3, G x r s))) i j =
      ∫ x : E3, (-(A * F x) + c • (B * G x)) i j := by
  have hAF := matrix_left_mul_integrable A F hF i j
  have hBG := matrix_left_mul_integrable B G hG i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  rw [matrix_mul_integral A F hF i j, matrix_mul_integral B G hG i j]
  calc
    _ = (∫ x : E3, -(A * F x) i j) +
        (∫ x : E3, c * (B * G x) i j) := by
          rw [integral_neg, integral_const_mul]
    _ = ∫ x : E3, -(A * F x) i j + c * (B * G x) i j := by
          exact (integral_add hAF.neg (hBG.const_mul c)).symm

/-- An integrable real spatial field viewed as a complex tempered distribution. -/
def integrableRealTempered (f : E3 → ℝ)
    (hfc : Integrable (fun x : E3 => (f x : ℂ)) volume) : TD :=
  MeasureTheory.Lp.toTemperedDistribution
    (Integrable.toL1 (fun x => (f x : ℂ)) hfc : Lp ℂ 1 volume)

/-- Its action on a real smooth compact test is the actual complexified integral. -/
theorem integrableRealTempered_apply
    (f : E3 → ℝ) (hfc : Integrable (fun x : E3 => (f x : ℂ)) volume)
    (φ : 𝓢(E3, ℂ)) :
    integrableRealTempered f hfc φ =
      ∫ x : E3, φ x * (f x : ℂ) := by
  simp only [integrableRealTempered, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [Integrable.coeFn_toL1 hfc] with x hx
  rw [hx]
  simp [smul_eq_mul]

/-- Its action on a real smooth compact test is the actual complexified integral. -/
theorem integrableRealTempered_apply_real_test
    (f : E3 → ℝ) (hfc : Integrable (fun x : E3 => (f x : ℂ)) volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) :
    integrableRealTempered f hfc (complexifySchwartz (realTestToSchwartz ψ)) =
      ∫ x : E3, (ψ x : ℂ) * (f x : ℂ) := by
  rw [integrableRealTempered_apply]
  congr 1

/-- The actual 240-by-240 matrix of distributions associated with integrable entries. -/
def rootIntegrableMatrixTempered (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume) :
    Matrix (Fin 240) (Fin 240) TD :=
  fun i j => integrableRealTempered (fun x => D x i j) (hD i j)

/-- Every matrix entry acts by its spatial integral on any complex Schwartz test. -/
theorem rootIntegrableMatrixTempered_eval
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    temperedMatrixEval (rootIntegrableMatrixTempered D hD) φ i j =
      ∫ x : E3, φ x * (D x i j : ℂ) := by
  exact integrableRealTempered_apply (fun x => D x i j) (hD i j) φ

/-- In particular, this is the integral used by the real compact-test source equation. -/
theorem rootIntegrableMatrixTempered_eval_real_test
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    temperedMatrixEval (rootIntegrableMatrixTempered D hD)
      (complexifySchwartz (realTestToSchwartz ψ)) i j =
      ∫ x : E3, (ψ x : ℂ) * (D x i j : ℂ) := by
  exact integrableRealTempered_apply_real_test (fun x => D x i j) (hD i j) ψ

/-- Complex inclusion commutes with the Laplacian on each real compact test. -/
theorem complex_real_test_laplacian_apply
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) (x : E3) :
    (Δ (complexifySchwartz (realTestToSchwartz ψ))) x =
      (greenTestLaplacian ψ x : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  change Δ (Complex.ofRealCLM ∘ (ψ : E3 → ℝ)) x = _
  rw [(ψ.contDiff.contDiffAt.of_le
    (by exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).laplacian_CLM_comp_left]
  rw [green_test_laplacian_apply]
  rfl

/-- The same matrix distribution acts on the Laplacian test by the expected integral. -/
theorem rootIntegrableMatrixTempered_eval_laplacian_test
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    temperedMatrixEval (rootIntegrableMatrixTempered D hD)
      (Δ (complexifySchwartz (realTestToSchwartz ψ))) i j =
      ∫ x : E3, (greenTestLaplacian ψ x : ℂ) * (D x i j : ℂ) := by
  rw [rootIntegrableMatrixTempered_eval]
  apply integral_congr_ae
  filter_upwards with x
  rw [complex_real_test_laplacian_apply]

theorem weighted_weak_integrand_apply
    (D : E3 → RM) (mu eta : ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (x : E3) (i j : Fin 240) :
    (-(rootComplexKinetic eta *
        weightedComplexMatrix D (Δ (complexifySchwartz (realTestToSchwartz ψ))) x) +
      (mu : ℂ)^2 • (rootComplexLaplacian *
        weightedComplexMatrix D (complexifySchwartz (realTestToSchwartz ψ)) x)) i j =
      (pointWeakIntegrand ψ mu eta D i j x : ℂ) := by
  have hZ :
      (rootComplexKinetic eta *
          weightedComplexMatrix D (Δ (complexifySchwartz (realTestToSchwartz ψ))) x) i j =
        (greenTestLaplacian ψ x : ℂ) *
          ((((1 : RM) + eta • rootGraphLaplacian) * D x) i j : ℂ) := by
    rw [weightedComplexMatrix, complex_real_test_laplacian_apply,
      root_complex_kinetic_eq_map, Matrix.mul_smul, ← Matrix.map_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rfl
  have hL :
      (rootComplexLaplacian *
          weightedComplexMatrix D (complexifySchwartz (realTestToSchwartz ψ)) x) i j =
        (ψ x : ℂ) * ((rootGraphLaplacian * D x) i j : ℂ) := by
    rw [weightedComplexMatrix, rootComplexLaplacian, Matrix.mul_smul, ← Matrix.map_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rfl
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, hZ, hL]
  simp [pointWeakIntegrand, smul_eq_mul]
  ring

/-- Global entrywise L¹ supplies the integrability needed for source subtraction. -/
theorem root_l1_point_weak_integrand_integrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    Integrable (pointWeakIntegrand ψ mu eta D i j) volume := by
  let φ : 𝓢(E3, ℂ) := complexifySchwartz (realTestToSchwartz ψ)
  let F : E3 → CM := weightedComplexMatrix D (Δ φ)
  let G : E3 → CM := weightedComplexMatrix D φ
  have hF : ∀ r s : Fin 240, Integrable (fun x : E3 => F x r s) volume := by
    intro r s
    simpa only [F, weightedComplexMatrix_apply] using
      schwartz_mul_entry_integrable D hD (Δ φ) r s
  have hG : ∀ r s : Fin 240, Integrable (fun x : E3 => G x r s) volume := by
    intro r s
    simpa only [G, weightedComplexMatrix_apply] using
      schwartz_mul_entry_integrable D hD φ r s
  apply (Integrable.iff_ofReal (𝕜 := ℂ)).2
  convert matrix_weak_integrable (rootComplexKinetic eta) rootComplexLaplacian
    F G hF hG ((mu : ℂ)^2) i j using 1
  funext x
  exact (weighted_weak_integrand_apply D mu eta ψ x i j).symm

/-- The actual complex tempered-matrix weak operator equals the complexification
of the paper's real weak integral for every globally L¹ matrix difference. -/
theorem root_l1_matrix_weak_action_eq_integral
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    (-(rootComplexKinetic eta *
        temperedMatrixEval (rootIntegrableMatrixTempered D hD)
          (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
      (mu : ℂ)^2 • (rootComplexLaplacian *
        temperedMatrixEval (rootIntegrableMatrixTempered D hD)
          (complexifySchwartz (realTestToSchwartz ψ)))) i j =
      ∫ x : E3, (pointWeakIntegrand ψ mu eta D i j x : ℂ) := by
  let φ : 𝓢(E3, ℂ) := complexifySchwartz (realTestToSchwartz ψ)
  let F : E3 → CM := weightedComplexMatrix D (Δ φ)
  let G : E3 → CM := weightedComplexMatrix D φ
  have hF : ∀ r s : Fin 240, Integrable (fun x : E3 => F x r s) volume := by
    intro r s
    simpa only [F, weightedComplexMatrix_apply] using
      schwartz_mul_entry_integrable D hD (Δ φ) r s
  have hG : ∀ r s : Fin 240, Integrable (fun x : E3 => G x r s) volume := by
    intro r s
    simpa only [G, weightedComplexMatrix_apply] using
      schwartz_mul_entry_integrable D hD φ r s
  have hA : temperedMatrixEval (rootIntegrableMatrixTempered D hD) (Δ φ) =
      Matrix.of (fun r s => ∫ x : E3, F x r s) := by
    ext r s
    simpa only [F, weightedComplexMatrix_apply, Matrix.of_apply] using
      rootIntegrableMatrixTempered_eval D hD (Δ φ) r s
  have hB : temperedMatrixEval (rootIntegrableMatrixTempered D hD) φ =
      Matrix.of (fun r s => ∫ x : E3, G x r s) := by
    ext r s
    simpa only [G, weightedComplexMatrix_apply, Matrix.of_apply] using
      rootIntegrableMatrixTempered_eval D hD φ r s
  change (-(rootComplexKinetic eta *
      temperedMatrixEval (rootIntegrableMatrixTempered D hD) (Δ φ)) +
    (mu : ℂ)^2 • (rootComplexLaplacian *
      temperedMatrixEval (rootIntegrableMatrixTempered D hD) φ)) i j = _
  rw [hA, hB]
  have hOp := matrix_weak_integral (rootComplexKinetic eta)
    rootComplexLaplacian F G hF hG ((mu : ℂ)^2) i j
  rw [hOp]
  apply integral_congr_ae
  filter_upwards with x
  exact weighted_weak_integrand_apply D mu eta ψ x i j

/-- The concrete same-source equation supplies the exact homogeneous tempered
matrix weak premise for a globally L¹ difference. -/
theorem root_l1_same_source_weak_matrix_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval (rootIntegrableMatrixTempered D hD)
            (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 • (rootComplexLaplacian *
          temperedMatrixEval (rootIntegrableMatrixTempered D hD)
            (complexifySchwartz (realTestToSchwartz ψ))) = 0 := by
  have hzero := root_same_source_weak_difference_zero D mu eta hmu.le heta
    (fun ψ r s => root_l1_point_weak_integrand_integrable D hD mu eta ψ r s)
    hsource
  intro ψ
  ext r s
  rw [root_l1_matrix_weak_action_eq_integral]
  simp only [Matrix.zero_apply]
  calc
    (∫ x : E3, (pointWeakIntegrand ψ mu eta D r s x : ℂ)) =
        (↑(∫ x : E3, pointWeakIntegrand ψ mu eta D r s x) : ℂ) :=
      integral_complex_ofReal
    _ = 0 := by simp [hzero ψ r s]

/-- A globally L¹ same-source competitor has no positive tempered spectral
component. The massless zero component requires a separate uniqueness step. -/
theorem root_l1_same_source_positive_projected_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (l : Fin 5) (hl : l ≠ 0) (i j : Fin 240) :
    projectedTempered (rootIntegrableMatrixTempered D hD) l i j = 0 := by
  exact root_positive_projected_tempered_zero mu eta hmu heta
    (rootIntegrableMatrixTempered D hD)
    (root_l1_same_source_weak_matrix_zero D hD mu eta hmu heta hsource)
    l hl i j

/-- The remaining zero component is harmonic as a tempered distribution for
the same globally L¹ competitor class. -/
theorem root_l1_same_source_zero_projected_harmonic
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    Δ (projectedTempered (rootIntegrableMatrixTempered D hD) 0 i j) = 0 :=
  root_zero_projected_tempered_harmonic mu eta (rootIntegrableMatrixTempered D hD)
    (root_l1_same_source_weak_matrix_zero D hD mu eta hmu heta hsource) i j

/-- The same zero component is annihilated by the squared-frequency Fourier
multiplier. Its nontrivial kernel is the remaining Liouville obligation. -/
theorem root_l1_same_source_zero_frequency_square_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    fourierMultiplierCLM ℂ (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2))
      (projectedTempered (rootIntegrableMatrixTempered D hD) 0 i j) = 0 :=
  root_zero_projected_frequency_square_zero mu eta (rootIntegrableMatrixTempered D hD)
    (root_l1_same_source_weak_matrix_zero D hD mu eta hmu heta hsource) i j

end

end Continuance.SourcePairFiltering
