import Continuance.SourcePairFiltering.GreenHarmonicSpatial
import Continuance.SourcePairFiltering.GreenUniquenessReduction
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# PUB04: uniqueness of a classical decaying matrix difference

The actual 240-by-240 root-graph operator has no nonzero globally twice
continuously differentiable matrix solution decaying to zero at spatial
infinity and satisfying its homogeneous equation everywhere. Matrix entries
use the finite-dimensional sup norm. Each projected entry is a continuous
linear image of the matrix field, so its smoothness, decay and Laplacian pass
through the five concrete graph projectors. The four screened scalar
uniqueness theorems and the harmonic zero-sector theorem then apply.

This theorem states uniqueness of a classical zero-source *difference*.
Regularity of a difference between arbitrary distributional point-source
competitors at the singular origin remains a separate obligation.
-/

namespace Continuance.SourcePairFiltering

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
noncomputable local instance : NormedAddCommGroup RM := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ RM := Matrix.normedSpace

private noncomputable def projectEntry (l : Fin 5) (i j : Fin 240) : RM →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j : (Fin 240 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : RM →L[ℝ] (Fin 240 → ℝ))).comp
      ((mulLeftLinearMap (Fin 240) ℝ (rootTableProjector l)).toContinuousLinearMap)

private theorem projected_entry_laplacian
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (l : Fin 5) (i j : Fin 240) (x : E3) :
    Laplacian.laplacian (fun y => projectEntry l i j (D y)) x =
      projectEntry l i j (Laplacian.laplacian D x) := by
  change Laplacian.laplacian ((projectEntry l i j) ∘ D) x =
    (projectEntry l i j) (Laplacian.laplacian D x)
  exact (hD.contDiffAt (x := x)).laplacian_CLM_comp_left

private theorem projected_entry_equation
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (mu eta : ℝ)
    (heq : ∀ x,
      (((1 : RM) + eta • rootGraphLaplacian) *
        (-(Laplacian.laplacian D x)) +
        mu ^ 2 • (rootGraphLaplacian * D x)) = 0)
    (l : Fin 5) (i j : Fin 240) (x : E3) :
    -(1 + eta * rootLaplacianEigenvalue l) *
        Laplacian.laplacian (fun y => projectEntry l i j (D y)) x +
      mu ^ 2 * rootLaplacianEigenvalue l *
        projectEntry l i j (D x) = 0 := by
  have hproj := congrArg (fun M : RM => (rootTableProjector l * M) i j) (heq x)
  rw [root_projector_homogeneous_operator] at hproj
  simp only [Matrix.mul_zero, Matrix.zero_apply] at hproj
  rw [projected_entry_laplacian D hD l i j x]
  change -(1 + eta * rootLaplacianEigenvalue l) *
      (rootTableProjector l * Laplacian.laplacian D x) i j +
    mu ^ 2 * rootLaplacianEigenvalue l *
      (rootTableProjector l * D x) i j = 0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_neg, Matrix.neg_apply] at hproj
  linarith

/-- Every globally C², decaying solution of the concrete homogeneous
240-root matrix spatial equation is zero, including its massless sector. -/
theorem root_classical_matrix_unique
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (heq : ∀ x,
      (((1 : RM) + eta • rootGraphLaplacian) *
        (-(Laplacian.laplacian D x)) +
        mu ^ 2 • (rootGraphLaplacian * D x)) = 0) :
    ∀ x, D x = 0 := by
  apply root_matrix_eq_zero_of_projected_eq_zero D
  intro l x
  ext i j
  have hreg : ContDiff ℝ 2 (fun y => projectEntry l i j (D y)) ∧
      Filter.Tendsto (fun y => projectEntry l i j (D y))
        (Filter.cocompact E3) (nhds 0) := by
    constructor
    · exact (projectEntry l i j).contDiff.comp hD
    · simpa [Function.comp_def] using
        (projectEntry l i j).continuous.continuousAt.tendsto.comp hdecay
  have hmode (y : E3) :=
    projected_entry_equation D hD mu eta heq l i j y
  have hvanish : ∀ y, projectEntry l i j (D y) = 0 := by
    by_cases hl : l = 0
    · subst l
      exact root_zero_mode_spatial_unique mu eta hreg.1 hreg.2 hmode
    · exact root_screened_mode_spatial_unique mu eta hmu heta l hl
        hreg.1 hreg.2 hmode
  change projectEntry l i j (D x) = 0
  exact hvanish x

end Continuance.SourcePairFiltering
