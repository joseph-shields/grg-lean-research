import Continuance.SourcePairFiltering.GreenScalarSpatialSource
import Mathlib.Tactic

/-!
# PUB04: scalar sources bound to the 240-root spectral sectors

The kinetic factor and graph eigenvalue in each actual spectral sector
match the scalar screening rate. The scalar distributional Yukawa theorem
therefore gives each sector's point source, and projector completeness gives
the identity coefficient after the five sector results are summed.
-/

namespace Continuance.SourcePairFiltering
open MeasureTheory
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable def greenRootSectorOperatorTest
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (l : Fin 5) : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤ :=
  -(1 + eta * rootLaplacianEigenvalue l) • greenTestLaplacian φ +
    (mu ^ 2 * rootLaplacianEigenvalue l) • φ

theorem green_root_sector_operator_test_apply
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (l : Fin 5) (x : E3) :
    greenRootSectorOperatorTest φ mu eta l x =
      -(1 + eta * rootLaplacianEigenvalue l) * greenTestLaplacian φ x +
        mu ^ 2 * rootLaplacianEigenvalue l * φ x := by
  simp [greenRootSectorOperatorTest, smul_eq_mul]

theorem green_root_sector_operator_eq_scalar
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (heta : 0 ≤ eta) (l : Fin 5) (x : E3) :
    greenRootSectorOperatorTest φ mu eta l x =
      (1 + eta * rootLaplacianEigenvalue l) *
        greenScalarOperatorTest φ (rootScreeningRate mu eta l) x := by
  rw [green_root_sector_operator_test_apply, green_scalar_operator_test_apply,
    root_screening_rate_square mu eta heta l]
  have hk := root_kinetic_positive eta heta l
  field_simp [ne_of_gt hk]

theorem green_root_sector_spatial_source
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta) (l : Fin 5) :
    (∫ x : E3, greenRootSectorOperatorTest φ mu eta l x *
      (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))) = φ 0 := by
  have hk := root_kinetic_positive eta heta l
  have hs := point_yukawa_normalized_distributional_source φ
    (rootScreeningRate mu eta l) (root_screening_rate_nonnegative mu eta hmu l)
  calc
    _ = ∫ x : E3, greenScalarOperatorTest φ (rootScreeningRate mu eta l) x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ / (4 * Real.pi)) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [green_root_sector_operator_eq_scalar φ mu eta heta l x]
          field_simp [ne_of_gt hk, Real.pi_ne_zero]
    _ = φ 0 := hs

theorem root_green_sector_source_sum
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (mu eta : ℝ) (hmu : 0 ≤ mu) (heta : 0 ≤ eta) (i j : Fin 240) :
    (∑ l : Fin 5, rootTableProjector l i j *
      (∫ x : E3, greenRootSectorOperatorTest φ mu eta l x *
        (yukawaRadial (rootScreeningRate mu eta l) ‖x‖ /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))))) =
      (1 : Matrix (Fin 240) (Fin 240) ℝ) i j * φ 0 := by
  simp_rw [green_root_sector_spatial_source φ mu eta hmu heta]
  rw [← Finset.sum_mul]
  change (∑ l : Fin 5, rootTableProjector l) i j * φ 0 = _
  rw [root_table_projector_complete]
end Continuance.SourcePairFiltering
