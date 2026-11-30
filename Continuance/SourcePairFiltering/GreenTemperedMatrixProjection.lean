import Continuance.SourcePairFiltering.GreenUniquenessReduction
import Continuance.SourcePairFiltering.GreenTemperedScreenedUniqueness
import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# PUB04: tempered matrix-sector projection

The actual 240-root real matrices are included in complex matrices and their
projector identities are checked there. A matrix of tempered distributions
satisfying the homogeneous real-compact-test matrix weak equation has zero
projection in each of the four positive sectors. If its zero sector also
vanishes, projector completeness forces the whole matrix to vanish.

The zero sector is proved harmonic and annihilated by the squared-frequency
Fourier multiplier. Its uniqueness needs an additional decay or integrability
argument. Constructing the weak premise from an arbitrary point-source
competitor is still open.
-/

namespace Continuance.SourcePairFiltering

open FourierTransform TemperedDistribution
open scoped SchwartzMap Laplacian

noncomputable section

private abbrev CM := Matrix (Fin 240) (Fin 240) ℂ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev TD := 𝓢'(E3, ℂ)

def rootComplexProjector (l : Fin 5) : CM :=
  (rootTableProjector l).map Complex.ofRealHom

def rootComplexLaplacian : CM :=
  rootGraphLaplacian.map Complex.ofRealHom


theorem root_complex_projector_eigen (l : Fin 5) :
    rootComplexProjector l * rootComplexLaplacian =
      (rootLaplacianEigenvalue l : ℂ) • rootComplexProjector l := by
  unfold rootComplexProjector rootComplexLaplacian
  have h := congrArg (fun M : Matrix (Fin 240) (Fin 240) ℝ =>
    M.map Complex.ofRealHom) (root_projector_left_laplacian_eigen l)
  simpa [Matrix.map_mul, Matrix.map_smul] using h

def rootComplexKinetic (eta : ℝ) : CM :=
  1 + (eta : ℂ) • rootComplexLaplacian

private theorem root_complex_projector_kinetic (eta : ℝ) (l : Fin 5) :
    rootComplexProjector l * rootComplexKinetic eta =
      (1 + eta * rootLaplacianEigenvalue l : ℂ) • rootComplexProjector l := by
  simp only [rootComplexKinetic, Matrix.mul_add, mul_one, Matrix.mul_smul,
    root_complex_projector_eigen, add_smul, smul_smul, one_smul]

theorem root_complex_projector_weak_operator
    (mu eta : ℝ) (l : Fin 5) (A B : CM) :
    rootComplexProjector l *
      (-(rootComplexKinetic eta * A) +
        (mu : ℂ)^2 • (rootComplexLaplacian * B)) =
      -(1 + eta * rootLaplacianEigenvalue l : ℂ) •
        (rootComplexProjector l * A) +
        (mu^2 * rootLaplacianEigenvalue l : ℂ) •
        (rootComplexProjector l * B) := by
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc,
    root_complex_projector_kinetic, root_complex_projector_eigen, neg_smul]
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]
  ring

theorem root_complex_projector_complete :
    ∑ l : Fin 5, rootComplexProjector l = (1 : CM) := by
  have h := congrArg (fun M : Matrix (Fin 240) (Fin 240) ℝ =>
    M.map Complex.ofRealHom) root_table_projector_complete
  ext i j
  have hij := congrArg (fun M : CM => M i j) h
  simpa [rootComplexProjector, Matrix.sum_apply, Matrix.map_apply, Matrix.one_apply] using hij

theorem root_complex_projected_weak_equation
    (mu eta : ℝ) (l : Fin 5) (A B : CM)
    (h : -(rootComplexKinetic eta * A) +
      (mu : ℂ)^2 • (rootComplexLaplacian * B) = 0) :
    -(1 + eta * rootLaplacianEigenvalue l : ℂ) •
      (rootComplexProjector l * A) +
      (mu^2 * rootLaplacianEigenvalue l : ℂ) •
      (rootComplexProjector l * B) = 0 := by
  have hp := congrArg (fun M : CM => rootComplexProjector l * M) h
  simpa only [root_complex_projector_weak_operator, Matrix.mul_zero] using hp

def temperedMatrixEval
    (D : Matrix (Fin 240) (Fin 240) TD) (φ : 𝓢(E3, ℂ)) : CM :=
  fun i j => D i j φ

def projectedTempered
    (D : Matrix (Fin 240) (Fin 240) TD)
    (l : Fin 5) (i j : Fin 240) : TD :=
  ∑ k : Fin 240, (rootComplexProjector l i k) • D k j

private theorem projectedTempered_apply
    (D : Matrix (Fin 240) (Fin 240) TD)
    (l : Fin 5) (i j : Fin 240) (φ : 𝓢(E3, ℂ)) :
    projectedTempered D l i j φ =
      (rootComplexProjector l * temperedMatrixEval D φ) i j := by
  simp [projectedTempered, temperedMatrixEval, Matrix.mul_apply]

theorem root_positive_projected_tempered_zero
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (D : Matrix (Fin 240) (Fin 240) TD)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 •
          (rootComplexLaplacian *
            temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ))) = 0)
    (l : Fin 5) (hl : l ≠ 0) (i j : Fin 240) :
    projectedTempered D l i j = 0 := by
  apply root_screened_real_compact_test_weak_unique mu eta hmu heta l hl
  intro ψ
  have hp := root_complex_projected_weak_equation mu eta l
    (temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ))))
    (temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ)))
    (hweak ψ)
  have hpij := congrArg (fun M : CM => M i j) hp
  simpa [Matrix.add_apply, Matrix.smul_apply, projectedTempered_apply] using hpij

set_option maxRecDepth 2048 in
/-- The zero spectral component of a homogeneous tempered matrix solution is
harmonic as a tempered distribution on all Schwartz tests. -/
theorem root_zero_projected_tempered_harmonic
    (mu eta : ℝ)
    (D : Matrix (Fin 240) (Fin 240) TD)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 •
          (rootComplexLaplacian *
            temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ))) = 0)
    (i j : Fin 240) :
    Δ (projectedTempered D 0 i j) = 0 := by
  let u : TD := projectedTempered D 0 i j
  have hreal (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) :
      u (Δ (complexifySchwartz (realTestToSchwartz ψ))) = 0 := by
    have hp := root_complex_projected_weak_equation mu eta 0
      (temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ))))
      (temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ)))
      (hweak ψ)
    have hpij := congrArg (fun M : CM => M i j) hp
    simpa [u, rootLaplacianEigenvalue, Matrix.add_apply, Matrix.smul_apply,
      projectedTempered_apply] using hpij
  let lap := LineDeriv.laplacianCLM ℂ E3 𝓢(E3, ℂ)
  let U : 𝓢(E3, ℂ) →L[ℂ] ℂ := u
  let v : 𝓢(E3, ℂ) →L[ℂ] ℂ := U.comp lap
  have hv (φ : 𝓢(E3, ℂ)) : v φ = u (Δ φ) := by
    simp only [v, ContinuousLinearMap.comp_apply]
    rw [SchwartzMap.laplacianCLM_eq]
    simp only [U]
    exact Eq.refl _
  have hall (φ : 𝓢(E3, ℂ)) : u (Δ φ) = 0 := by
    rw [← hv]
    apply continuous_linear_zero_of_real_smooth_compact_test v
    intro ψ
    rw [hv]
    exact hreal ψ
  ext φ
  simpa [u] using hall φ

/-- Its Fourier multiplier by squared frequency vanishes; the symbol is zero
at the origin, so this fact alone does not give uniqueness. -/
theorem root_zero_projected_frequency_square_zero
    (mu eta : ℝ)
    (D : Matrix (Fin 240) (Fin 240) TD)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 •
          (rootComplexLaplacian *
            temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ))) = 0)
    (i j : Fin 240) :
    fourierMultiplierCLM ℂ (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2))
      (projectedTempered D 0 i j) = 0 := by
  let u : TD := projectedTempered D 0 i j
  have hu : Δ u = 0 := root_zero_projected_tempered_harmonic mu eta D hweak i j
  have hlap := laplacian_eq_fourierMultiplierCLM (F := ℂ) u
  rw [hu] at hlap
  have hb : (-(2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  exact (smul_eq_zero.mp hlap.symm).resolve_left hb

theorem root_tempered_matrix_zero_of_zero_mode
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (D : Matrix (Fin 240) (Fin 240) TD)
    (hweak : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval D (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 •
          (rootComplexLaplacian *
            temperedMatrixEval D (complexifySchwartz (realTestToSchwartz ψ))) = 0)
    (hzero : ∀ i j : Fin 240, projectedTempered D 0 i j = 0) :
    D = 0 := by
  have hproj (l : Fin 5) (i j : Fin 240) : projectedTempered D l i j = 0 := by
    by_cases hl : l = 0
    · subst l
      exact hzero i j
    · exact root_positive_projected_tempered_zero mu eta hmu heta D hweak l hl i j
  have hD (φ : 𝓢(E3, ℂ)) : temperedMatrixEval D φ = 0 := by
    have hp (l : Fin 5) : rootComplexProjector l * temperedMatrixEval D φ = 0 := by
      ext i j
      have h := congrArg (fun u : TD => u φ) (hproj l i j)
      simpa [projectedTempered_apply] using h
    calc
      temperedMatrixEval D φ =
          (∑ l : Fin 5, rootComplexProjector l) * temperedMatrixEval D φ := by
            rw [root_complex_projector_complete, one_mul]
      _ = ∑ l : Fin 5, rootComplexProjector l * temperedMatrixEval D φ := by
            rw [Finset.sum_mul]
      _ = 0 := by simp [hp]
  ext i j φ
  have h := congrArg (fun M : CM => M i j) (hD φ)
  simpa [temperedMatrixEval] using h

end

end Continuance.SourcePairFiltering
