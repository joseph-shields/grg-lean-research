import Continuance.SourcePairFiltering.RootPinningConcrete
import Continuance.SourcePairFiltering.GreenAssembly

/-!
# PUB04 radial Green matrix on the supplied root graph

This binds the finite spectral Green calculation to the actual 240-root
Laplacian. The statements here are on positive spatial radius; the
distributional source identity is in `GreenMatrixSpatialSource.lean`.
Uniqueness remains separate.
-/

namespace Continuance.SourcePairFiltering

noncomputable def rootScreeningRate (mu eta : ℝ) (l : Fin 5) : ℝ :=
  mu * Real.sqrt (rootLaplacianEigenvalue l /
    (1 + eta * rootLaplacianEigenvalue l))

theorem root_kinetic_positive (eta : ℝ) (heta : 0 ≤ eta) (l : Fin 5) :
    0 < 1 + eta * rootLaplacianEigenvalue l := by
  have h := mul_nonneg heta (root_laplacian_eigenvalue_nonnegative l)
  linarith

theorem root_screening_rate_nonnegative
    (mu eta : ℝ) (hmu : 0 ≤ mu) (l : Fin 5) :
    0 ≤ rootScreeningRate mu eta l := by
  unfold rootScreeningRate
  exact mul_nonneg hmu (Real.sqrt_nonneg _)

theorem root_screening_rate_pos
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0) :
    0 < rootScreeningRate mu eta l := by
  have hlevel : 0 < rootLaplacianEigenvalue l := by
    fin_cases l <;> norm_num [rootLaplacianEigenvalue] at *
  have hden := root_kinetic_positive eta heta l
  unfold rootScreeningRate
  exact mul_pos hmu (Real.sqrt_pos.2 (div_pos hlevel hden))

theorem root_screening_rate_square
    (mu eta : ℝ) (heta : 0 ≤ eta) (l : Fin 5) :
    rootScreeningRate mu eta l ^ 2 =
      mu ^ 2 * rootLaplacianEigenvalue l /
        (1 + eta * rootLaplacianEigenvalue l) := by
  have hden := root_kinetic_positive eta heta l
  have hq : 0 ≤ rootLaplacianEigenvalue l /
      (1 + eta * rootLaplacianEigenvalue l) :=
    div_nonneg (root_laplacian_eigenvalue_nonnegative l) hden.le
  unfold rootScreeningRate
  rw [mul_pow, Real.sq_sqrt hq]
  ring

theorem root_screening_rate_zero (mu eta : ℝ) :
    rootScreeningRate mu eta 0 = 0 := by
  simp [rootScreeningRate, rootLaplacianEigenvalue]

noncomputable def rootGreenMatrix (mu eta radius : ℝ) :
    Matrix (Fin 240) (Fin 240) ℝ :=
  greenMatrix rootTableProjector rootLaplacianEigenvalue
    (rootScreeningRate mu eta) eta radius

theorem root_kinetic_operator (eta : ℝ) :
    spectralKernel rootTableProjector
      (fun l => 1 + eta * rootLaplacianEigenvalue l) =
    (1 : Matrix (Fin 240) (Fin 240) ℝ) +
      eta • rootGraphLaplacian := by
  calc
    spectralKernel rootTableProjector
        (fun l => 1 + eta * rootLaplacianEigenvalue l) =
      (∑ l : Fin 5, rootTableProjector l) +
        eta • (∑ l : Fin 5,
          rootLaplacianEigenvalue l • rootTableProjector l) := by
            simp [spectralKernel, add_smul, Finset.sum_add_distrib,
              Finset.smul_sum, smul_smul]
    _ = (1 : Matrix (Fin 240) (Fin 240) ℝ) +
        eta • rootGraphLaplacian := by
          rw [root_table_projector_complete,
            root_laplacian_projector_expansion]

theorem root_green_radial_equation
    (mu eta radius : ℝ) (heta : 0 ≤ eta) (hr : 0 < radius) :
    spectralKernel rootTableProjector
      (fun l => 1 + eta * rootLaplacianEigenvalue l) *
        (-(greenMatrixSecond rootTableProjector rootLaplacianEigenvalue
              (rootScreeningRate mu eta) eta radius +
            (2 / radius) •
              greenMatrixFirst rootTableProjector rootLaplacianEigenvalue
                (rootScreeningRate mu eta) eta radius)) +
      (mu ^ 2) •
        (rootGraphLaplacian * rootGreenMatrix mu eta radius) = 0 := by
  have h := green_matrix_radial_equation rootTableProjector
    root_table_projector_orthogonal rootLaplacianEigenvalue
    (rootScreeningRate mu eta) mu eta radius hr
    (fun l => ne_of_gt (root_kinetic_positive eta heta l))
    (root_screening_rate_square mu eta heta)
  simpa [rootGreenMatrix, spectralKernel,
    root_laplacian_projector_expansion] using h

theorem root_green_concrete_field_equation
    (mu eta radius : ℝ) (heta : 0 ≤ eta) (hr : 0 < radius) :
    ((1 : Matrix (Fin 240) (Fin 240) ℝ) +
      eta • rootGraphLaplacian) *
        (-(greenMatrixSecond rootTableProjector rootLaplacianEigenvalue
              (rootScreeningRate mu eta) eta radius +
            (2 / radius) •
              greenMatrixFirst rootTableProjector rootLaplacianEigenvalue
                (rootScreeningRate mu eta) eta radius)) +
      (mu ^ 2) •
        (rootGraphLaplacian * rootGreenMatrix mu eta radius) = 0 := by
  rw [← root_kinetic_operator]
  exact root_green_radial_equation mu eta radius heta hr

theorem root_green_zero_plus_screened (mu eta radius : ℝ) :
    rootGreenMatrix mu eta radius =
      (1 / (4 * Real.pi * radius)) • rootTableProjector 0 +
      ∑ l ∈ Finset.univ.erase (0 : Fin 5),
        (yukawaRadial (rootScreeningRate mu eta l) radius /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))) •
            rootTableProjector l := by
  exact green_matrix_zero_plus_screened rootTableProjector
    rootLaplacianEigenvalue (rootScreeningRate mu eta)
    eta radius 0 (by simp [rootLaplacianEigenvalue])
    (root_screening_rate_zero mu eta)

end Continuance.SourcePairFiltering
