import Continuance.SourcePairFiltering.GreenRadialTestAdmissibility
import Continuance.SourcePairFiltering.GreenTestPolarReduction
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic

/-!
# PUB04: the actual spatial Laplacian remains a test function

This bundles the standard Euclidean Laplacian of an arbitrary smooth compactly
supported spatial test, then pairs it with the genuine Green distribution.
It fixes the precise left-hand side of the point-source equation. The angular
identity identifying its sphere mean with the radial derivatives is separate.
-/

namespace Continuance.SourcePairFiltering

open InnerProductSpace Laplacian MeasureTheory

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- Mathlib's two directional derivatives produce another smooth compactly
supported spatial test. -/
noncomputable def greenTestLaplacian
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤ :=
  LineDeriv.laplacianCLM ℝ EuclideanThree
    (TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) φ

/-- The bundled test is pointwise the standard Euclidean Laplacian, not an
unrelated radial operator. -/
theorem green_test_laplacian_apply
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (x : EuclideanThree) :
    greenTestLaplacian φ x = Δ (φ : EuclideanThree → ℝ) x := by
  rw [greenTestLaplacian,
    LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ EuclideanThree) φ,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
    TestFunction.lineDerivCLM_eq_fderivCLM]
  simp only [TestFunction.fderivCLM_apply]
  simp
  have hfun : (⇑(LineDeriv.lineDerivOp
      ((stdOrthonormalBasis ℝ EuclideanThree) i) φ)) =
      (fun y : EuclideanThree =>
        (fderiv ℝ (φ : EuclideanThree → ℝ) y)
          ((stdOrthonormalBasis ℝ EuclideanThree) i)) := by
    funext y
    simp only [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
      TestFunction.lineDerivCLM_apply]
    simp
    exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hfun]
  have hd : DifferentiableAt ℝ
      (fderiv ℝ (φ : EuclideanThree → ℝ)) x :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The actual spatial Laplacian may be paired with every concrete Green
matrix entry, and its three-dimensional integral has the checked physical
polar formula. -/
theorem root_green_entry_laplacian_polar
    (mu eta : ℝ) (hmu : 0 ≤ mu) (i j : Fin 240)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    (∫ x : EuclideanThree,
      (Δ (φ : EuclideanThree → ℝ)) x *
        rootGreenMatrix mu eta ‖x‖ i j) =
      ∫ r in Set.Ioi (0 : ℝ),
        r ^ 2 * rootGreenMatrix mu eta r i j *
          (4 * Real.pi * greenSphericalMean (greenTestLaplacian φ) r) := by
  have hleft : (∫ x : EuclideanThree,
      (Δ (φ : EuclideanThree → ℝ)) x *
        rootGreenMatrix mu eta ‖x‖ i j) =
      ∫ x : EuclideanThree,
        greenTestLaplacian φ x *
          rootGreenMatrix mu eta ‖x‖ i j := by
    apply integral_congr_ae
    filter_upwards with x
    rw [green_test_laplacian_apply]
  rw [hleft, ← root_green_entry_distribution_apply mu eta hmu i j
    (greenTestLaplacian φ)]
  exact root_green_entry_distribution_polar mu eta hmu i j
    (greenTestLaplacian φ)

end Continuance.SourcePairFiltering
