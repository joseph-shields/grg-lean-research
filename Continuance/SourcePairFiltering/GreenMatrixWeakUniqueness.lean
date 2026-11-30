import Continuance.SourcePairFiltering.GreenWeakClassical
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# PUB04: weak uniqueness of the concrete matrix difference

Two integrations by parts and the test-function fundamental lemma transfer
the exact weak zero-source equation to the classical homogeneous operator.
The previous concrete matrix uniqueness theorem then removes all five sectors.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
noncomputable local instance : NormedAddCommGroup RM := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ RM := Matrix.normedSpace

private noncomputable def leftEntry (A : RM) (i j : Fin 240) : RM →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j : (Fin 240 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : RM →L[ℝ] (Fin 240 → ℝ))).comp
      ((mulLeftLinearMap (Fin 240) ℝ A).toContinuousLinearMap)

private theorem leftEntry_laplacian
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (A : RM) (i j : Fin 240) (x : E3) :
    Laplacian.laplacian (fun y => leftEntry A i j (D y)) x =
      (A * Laplacian.laplacian D x) i j := by
  change Laplacian.laplacian ((leftEntry A i j) ∘ D) x =
    (leftEntry A i j) (Laplacian.laplacian D x)
  exact (hD.contDiffAt (x := x)).laplacian_CLM_comp_left

/-- A globally C² decaying concrete matrix difference with zero weak source
on every smooth compactly supported spatial test is zero. -/
theorem root_weak_matrix_difference_unique
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hweak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3,
        (((1 : RM) + eta • rootGraphLaplacian) * D x) i j *
          Laplacian.laplacian (φ : E3 → ℝ) x) =
        ∫ x : E3, φ x * (mu ^ 2 * (rootGraphLaplacian * D x) i j)) :
    ∀ x, D x = 0 := by
  apply root_classical_matrix_unique D hD hdecay mu eta hmu heta
  intro x
  ext i j
  let Z : RM := 1 + eta • rootGraphLaplacian
  let B : E3 → ℝ := fun y => leftEntry Z i j (D y)
  let C : E3 → ℝ := fun y => mu ^ 2 * leftEntry rootGraphLaplacian i j (D y)
  have hB : ContDiff ℝ 2 B := (leftEntry Z i j).contDiff.comp hD
  have hC : Continuous C :=
    continuous_const.mul ((leftEntry rootGraphLaplacian i j).continuous.comp hD.continuous)
  have hweak' : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      (∫ y : E3, B y * Laplacian.laplacian (φ : E3 → ℝ) y) =
        ∫ y : E3, φ y * C y := by
    intro φ
    exact hweak φ i j
  have hpoint := weak_laplacian_eq_pointwise B C hB hC hweak' x
  rw [leftEntry_laplacian D hD Z i j x] at hpoint
  change (Z * Laplacian.laplacian D x) i j =
      mu ^ 2 * (rootGraphLaplacian * D x) i j at hpoint
  change (Z * -(Laplacian.laplacian D x) +
    mu ^ 2 • (rootGraphLaplacian * D x)) i j = 0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_neg, Matrix.neg_apply]
  linarith

end Continuance.SourcePairFiltering
