import Continuance.SourcePairFiltering.GreenMatrixSpatialSource
import Continuance.SourcePairFiltering.GreenMatrixWeakUniqueness
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# PUB04: admissible competing point-source kernels

The concrete Green matrix has an integrable point-source weak integrand.
A globally C² decaying difference has an integrable weak integrand too.
Splitting the same-source identity gives a zero-source weak equation for the
difference, so the checked matrix uniqueness theorem removes it.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
noncomputable local instance : NormedAddCommGroup RM := Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ RM := Matrix.normedSpace

/-- The concrete spatial weak-operator integrand for a matrix field. -/
noncomputable def pointWeakIntegrand
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (M : E3 → RM) (i j : Fin 240) (x : E3) : ℝ :=
  (-greenTestLaplacian φ x) * (((1 : RM) + eta • rootGraphLaplacian) * M x) i j +
    mu ^ 2 * φ x * (rootGraphLaplacian * M x) i j

private theorem pointWeakIntegrand_add
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (M N : E3 → RM) (i j : Fin 240) (x : E3) :
    pointWeakIntegrand φ mu eta (fun y => M y + N y) i j x =
      pointWeakIntegrand φ mu eta M i j x +
        pointWeakIntegrand φ mu eta N i j x := by
  simp only [pointWeakIntegrand, Matrix.mul_add, Matrix.add_apply]
  ring

private theorem pointWeakIntegrand_regular_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (D : E3 → RM) (hD : Continuous D) (i j : Fin 240) :
    Integrable (pointWeakIntegrand φ mu eta D i j) volume := by
  have hZ : Continuous (fun x : E3 =>
      ((((1 : RM) + eta • rootGraphLaplacian) * D x) i j)) := by
    fun_prop
  have hL : Continuous (fun x : E3 => (rootGraphLaplacian * D x) i j) := by
    fun_prop
  have h1 : Integrable (fun x : E3 =>
      (-greenTestLaplacian φ x) *
        ((((1 : RM) + eta • rootGraphLaplacian) * D x) i j)) volume :=
    ((greenTestLaplacian φ).continuous.neg.mul hZ).integrable_of_hasCompactSupport
      ((greenTestLaplacian φ).hasCompactSupport.neg.mul_right)
  have h2 : Integrable (fun x : E3 =>
      mu ^ 2 * φ x * (rootGraphLaplacian * D x) i j) volume := by
    have hs : HasCompactSupport (fun x : E3 => mu ^ 2 * φ x) :=
      φ.hasCompactSupport.mul_left
    exact ((continuous_const.mul φ.continuous).mul hL).integrable_of_hasCompactSupport
      hs.mul_right
  exact h1.add h2


/-- Subtraction of two same-source identities needs only integrability of the
competitor difference's weak integrand. No pointwise regularity or decay is
used in this step. -/
theorem root_same_source_weak_difference_zero
    (D : E3 → RM) (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hDint : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240, Integrable (pointWeakIntegrand φ mu eta D i j) volume)
    (hsource : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand φ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * φ 0) :
    ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240, (∫ x : E3, pointWeakIntegrand φ mu eta D i j x) = 0 := by
  intro φ i j
  let G : E3 → RM := fun y => rootGreenMatrix mu eta ‖y‖
  have hG : Integrable (pointWeakIntegrand φ mu eta G i j) volume :=
    root_green_distribution_integrand_integrable φ mu eta hmu heta i j
  have hsplit : (∫ x : E3, pointWeakIntegrand φ mu eta (fun y => G y + D y) i j x) =
      (∫ x : E3, pointWeakIntegrand φ mu eta G i j x) +
        (∫ x : E3, pointWeakIntegrand φ mu eta D i j x) := by
    calc
      _ = ∫ x : E3,
          pointWeakIntegrand φ mu eta G i j x +
            pointWeakIntegrand φ mu eta D i j x := by
              apply integral_congr_ae
              filter_upwards with x
              exact pointWeakIntegrand_add φ mu eta G D i j x
      _ = _ := integral_add hG (hDint φ i j)
  have hGreen : (∫ x : E3, pointWeakIntegrand φ mu eta G i j x) =
      (1 : RM) i j * φ 0 :=
    root_green_matrix_spatial_distributional_source φ mu eta hmu heta i j
  have hK := hsource φ i j
  change (∫ x : E3, pointWeakIntegrand φ mu eta (fun y => G y + D y) i j x) =
    (1 : RM) i j * φ 0 at hK
  rw [hsplit, hGreen] at hK
  linarith

private theorem pointWeakIntegrand_zero_unique
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hzero : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240, (∫ x : E3, pointWeakIntegrand φ mu eta D i j x) = 0) :
    ∀ x, D x = 0 := by
  apply root_weak_matrix_difference_unique D hD hdecay mu eta hmu heta
  intro φ i j
  let Z : RM := 1 + eta • rootGraphLaplacian
  have hZ : Continuous (fun x : E3 => (Z * D x) i j) := by fun_prop
  have hL : Continuous (fun x : E3 => (rootGraphLaplacian * D x) i j) := by fun_prop
  have h1 : Integrable (fun x : E3 =>
      (-greenTestLaplacian φ x) * (Z * D x) i j) volume :=
    ((greenTestLaplacian φ).continuous.neg.mul hZ).integrable_of_hasCompactSupport
      ((greenTestLaplacian φ).hasCompactSupport.neg.mul_right)
  have h2 : Integrable (fun x : E3 =>
      mu ^ 2 * φ x * (rootGraphLaplacian * D x) i j) volume := by
    have hs : HasCompactSupport (fun x : E3 => mu ^ 2 * φ x) :=
      φ.hasCompactSupport.mul_left
    exact ((continuous_const.mul φ.continuous).mul hL).integrable_of_hasCompactSupport
      hs.mul_right
  have hzero' := hzero φ i j
  change (∫ x : E3,
    (-greenTestLaplacian φ x) * (Z * D x) i j +
      mu ^ 2 * φ x * (rootGraphLaplacian * D x) i j) = 0 at hzero'
  rw [integral_add h1 h2] at hzero'
  have hfirst : (∫ x : E3, (-greenTestLaplacian φ x) * (Z * D x) i j) =
      -∫ x : E3, (Z * D x) i j * Laplacian.laplacian (φ : E3 → ℝ) x := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [green_test_laplacian_apply]
    ring
  have hsecond : (∫ x : E3, mu ^ 2 * φ x * (rootGraphLaplacian * D x) i j) =
      ∫ x : E3, φ x * (mu ^ 2 * (rootGraphLaplacian * D x) i j) := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hfirst, hsecond] at hzero'
  exact neg_add_eq_zero.mp hzero'


/-- A competing point-source kernel whose difference from the concrete Green
kernel is globally C² and decays to zero is the concrete kernel itself. -/
theorem root_admissible_point_source_unique
    (D : E3 → RM) (hD : ContDiff ℝ 2 D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand φ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * φ 0) :
    ∀ x, D x = 0 := by
  apply pointWeakIntegrand_zero_unique D hD hdecay mu eta hmu heta
  exact root_same_source_weak_difference_zero D mu eta hmu.le heta
    (fun φ i j => pointWeakIntegrand_regular_integrable φ mu eta D hD.continuous i j)
    hsource

end Continuance.SourcePairFiltering
