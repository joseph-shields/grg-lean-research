import Continuance.SourcePairFiltering.GreenSectorSpatialSource
import Mathlib.Tactic

/-!
# PUB04: the actual 240-root Green matrix point source

Each concrete Green-matrix entry is a finite sum of the checked scalar
Yukawa sectors. The graph kinetic and Laplacian matrices multiply those
sectors diagonally. After finite-sum integration, the scalar point sources
and completeness of the five actual graph projectors give `I δ₀` entrywise
against every compactly supported smooth spatial test.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem root_green_kinetic_spectral
    (mu eta radius : ℝ) (heta : 0 ≤ eta) :
    (((1 : Matrix (Fin 240) (Fin 240) ℝ) + eta • rootGraphLaplacian) *
      rootGreenMatrix mu eta radius) =
    spectralKernel rootTableProjector (fun l =>
      yukawaRadial (rootScreeningRate mu eta l) radius / (4 * Real.pi)) := by
  rw [← root_kinetic_operator eta]
  unfold rootGreenMatrix greenMatrix
  rw [spectral_kernel_product rootTableProjector root_table_projector_orthogonal]
  congr 1
  funext l
  have hk := root_kinetic_positive eta heta l
  field_simp [ne_of_gt hk]

theorem root_green_mass_spectral
    (mu eta radius : ℝ) :
    (rootGraphLaplacian * rootGreenMatrix mu eta radius) =
    spectralKernel rootTableProjector (fun l =>
      rootLaplacianEigenvalue l *
        (yukawaRadial (rootScreeningRate mu eta l) radius /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
  rw [root_laplacian_projector_expansion]
  unfold rootGreenMatrix greenMatrix
  exact spectral_kernel_product rootTableProjector root_table_projector_orthogonal _ _

theorem root_green_distribution_integrand_spectral
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (heta : 0 ≤ eta) (x : E3) (i j : Fin 240) :
    (-greenTestLaplacian φ x) *
      ((((1 : Matrix (Fin 240) (Fin 240) ℝ) + eta • rootGraphLaplacian) *
        rootGreenMatrix mu eta ‖x‖) i j) +
      mu ^ 2 * φ x * ((rootGraphLaplacian * rootGreenMatrix mu eta ‖x‖) i j) =
    ∑ l : Fin 5, rootTableProjector l i j *
      (greenRootSectorOperatorTest φ mu eta l x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
  rw [root_green_kinetic_spectral mu eta ‖x‖ heta,
    root_green_mass_spectral mu eta ‖x‖]
  simp only [spectralKernel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [green_root_sector_operator_test_apply]
  have hk := root_kinetic_positive eta heta l
  have hk' : 1 + rootLaplacianEigenvalue l * eta ≠ 0 := by nlinarith [hk]
  field_simp [ne_of_gt hk, hk', Real.pi_ne_zero]

private theorem root_sector_spatial_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (l : Fin 5) (i j : Fin 240) :
    Integrable (fun x : E3 => rootTableProjector l i j *
      (greenRootSectorOperatorTest φ mu eta l x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))))) volume := by
  have h := point_yukawa_test_integrable
    (rootScreeningRate mu eta l) (root_screening_rate_nonnegative mu eta hmu l)
    (greenRootSectorOperatorTest φ mu eta l)
  have hd := h.div_const (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))
  have hd' : Integrable (fun x : E3 =>
      greenRootSectorOperatorTest φ mu eta l x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) volume := by
    convert hd using 1
    funext x
    ring
  exact hd'.const_mul _

/-- The complete concrete point-source weak integrand is integrable, including
the massless singular sector. This permits honest subtraction from a competing
source identity. -/
theorem root_green_distribution_integrand_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta) (i j : Fin 240) :
    Integrable (fun x : E3 =>
      (-greenTestLaplacian φ x) *
        ((((1 : Matrix (Fin 240) (Fin 240) ℝ) + eta • rootGraphLaplacian) *
          rootGreenMatrix mu eta ‖x‖) i j) +
      mu ^ 2 * φ x * ((rootGraphLaplacian * rootGreenMatrix mu eta ‖x‖) i j)) volume := by
  have hs : Integrable (fun x : E3 => ∑ l : Fin 5, rootTableProjector l i j *
      (greenRootSectorOperatorTest φ mu eta l x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))))) volume :=
    integrable_finsetSum _ (fun l _ => root_sector_spatial_integrable φ mu eta hmu l i j)
  convert hs using 1
  ext x
  exact root_green_distribution_integrand_spectral φ mu eta heta x i j

/-- The actual 240-root Green matrix solves the kinetic-weighted spatial
point-source equation entrywise, tested against every smooth compactly
supported spatial function. -/
theorem root_green_matrix_spatial_distributional_source
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta) (i j : Fin 240) :
    (∫ x : E3,
      (-greenTestLaplacian φ x) *
        ((((1 : Matrix (Fin 240) (Fin 240) ℝ) + eta • rootGraphLaplacian) *
          rootGreenMatrix mu eta ‖x‖) i j) +
      mu ^ 2 * φ x * ((rootGraphLaplacian * rootGreenMatrix mu eta ‖x‖) i j)) =
      (1 : Matrix (Fin 240) (Fin 240) ℝ) i j * φ 0 := by
  calc
    _ = ∫ x : E3, ∑ l : Fin 5, rootTableProjector l i j *
          (greenRootSectorOperatorTest φ mu eta l x *
            (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
              (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
        apply integral_congr_ae
        filter_upwards with x
        exact root_green_distribution_integrand_spectral φ mu eta heta x i j
    _ = ∑ l : Fin 5, ∫ x : E3, rootTableProjector l i j *
          (greenRootSectorOperatorTest φ mu eta l x *
            (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
              (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
        exact integral_finsetSum Finset.univ (fun l _ =>
          root_sector_spatial_integrable φ mu eta hmu l i j)
    _ = ∑ l : Fin 5, rootTableProjector l i j *
          (∫ x : E3, greenRootSectorOperatorTest φ mu eta l x *
            (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
              (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) := by
        apply Finset.sum_congr rfl
        intro l _
        exact integral_const_mul _ _
    _ = (1 : Matrix (Fin 240) (Fin 240) ℝ) i j * φ 0 :=
      root_green_sector_source_sum φ mu eta hmu heta i j
end Continuance.SourcePairFiltering
