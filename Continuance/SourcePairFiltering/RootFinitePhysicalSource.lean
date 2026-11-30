import Continuance.SourcePairFiltering.EuclideanTwoSourceConvolution
import Continuance.SourcePairFiltering.RootFiniteRadialSource

/-!
# PUB04 graph-filtered physical finite-source response

This module replaces the radial-polar model kernel by the actual nested
three-dimensional source-pair convolution. The conditional factorization below
is discharged by `root_physical_filtered_signal` in HaarZonalConsequences.lean.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The actual spherical-density interaction in each source-graph sector,
with the same Yukawa and kinetic normalization as the radial model. -/
noncomputable def rootPhysicalResponseKernel
    (rhoA rhoB : ℝ → ℝ) (mu eta R : ℝ) :
    Matrix (Fin 240) (Fin 240) ℝ :=
  spectralKernel rootTableProjector (fun l =>
    twoSphericalDensityConvolution rhoA rhoB
      (rootScreeningRate mu eta l) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l)))

/-- Conditional physical source formula for the actual 240-root graph.
Its `HaarZonalLaw` premise is proved in HaarZonalPushforward.lean; the source's
physical coupling and contrast normalization remain separate. -/
theorem root_physical_filtered_signal_of_haar_zonal
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R supportA supportB a b : ℝ) (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R)
    (hZonal : HaarZonalLaw) :
    4 * Real.pi * R *
      rootSectorTraceFilter l
        (rootPinningProfile a *
          rootPhysicalResponseKernel rhoA rhoB mu eta R *
            rootPinningProfile b) =
      (rootPinningFactor a l * rootPinningFactor b l /
        (1 + eta * rootLaplacianEigenvalue l) *
          spatialFormFactor (volume : Measure EuclideanThree)
            (fun x => rhoA ‖x‖) (fun x => ‖x‖)
            (rootScreeningRate mu eta l) *
          spatialFormFactor (volume : Measure EuclideanThree)
            (fun y => rhoB ‖y‖) (fun y => ‖y‖)
            (rootScreeningRate mu eta l)) *
        Real.exp (-rootScreeningRate mu eta l * R) := by
  have hk := root_screening_rate_nonnegative mu eta hmu l
  have hkin := root_kinetic_positive eta heta l
  have hkinne : 1 + eta * rootLaplacianEigenvalue l ≠ 0 := ne_of_gt hkin
  have hRpos : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hfilter := root_trace_filter_pinning_response a b
    (fun m => twoSphericalDensityConvolution rhoA rhoB
      (rootScreeningRate mu eta m) R /
        (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue m))) l
  change rootSectorTraceFilter l
      (rootPinningProfile a *
        rootPhysicalResponseKernel rhoA rhoB mu eta R *
          rootPinningProfile b) =
    rootPinningFactor a l *
      (twoSphericalDensityConvolution rhoA rhoB
        (rootScreeningRate mu eta l) R /
          (4 * Real.pi * (1 + eta * rootLaplacianEigenvalue l))) *
      rootPinningFactor b l at hfilter
  rw [hfilter]
  rw [two_spherical_density_factorization_of_haar_shell
    rhoA rhoB (rootScreeningRate mu eta l) supportA supportB R
    hA hB hnormA hnormB hsupportA hsupportB hk hA0 hB0 hR
    (exterior_haar_yukawa_shell_of_zonal hZonal hk)]
  field_simp [hkinne, hRne, hpine]

end Continuance.SourcePairFiltering
