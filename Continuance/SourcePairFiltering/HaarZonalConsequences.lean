import Continuance.SourcePairFiltering.HaarZonalPushforward
import Continuance.SourcePairFiltering.RootFinitePhysicalSource

/-!
# Unconditional physical source formulas

The continuous zonal identity is now proved from physical sphere measure.
These theorems discharge that premise in the existing shell, two-source and
240-root graph calculations. The manuscript's coupling normalization and
source-form-factor positivity are separate obligations.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

theorem physical_one_source_factorization
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    sphericalDensityConvolution rho kappa observation =
      (Real.exp (-kappa * ‖observation‖) / ‖observation‖) *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rho ‖x‖) (fun x => ‖x‖) kappa := by
  apply physical_one_source_factorization_of_axial_haar_shell
    rho kappa support observation hrho hrho_normalized hrho_support hk hexterior
  intro r hr hs
  exact haar_zonal_yukawa_shell haar_zonal_law_checked hk hr
    (lt_of_le_of_lt hs hexterior)

theorem physical_two_source_product_factorization
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R) :
    (∫ p : EuclideanThree × EuclideanThree,
        rhoB ‖p.1‖ * rhoA ‖p.2‖ *
          euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2
        ∂((volume : Measure EuclideanThree).prod volume)) =
      Real.exp (-kappa * R) / R *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rhoA ‖x‖) (fun x => ‖x‖) kappa *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun y => rhoB ‖y‖) (fun y => ‖y‖) kappa :=
  physical_two_source_product_factorization_of_haar_zonal
    rhoA rhoB kappa supportA supportB R hA hB hnormA hnormB
    hsupportA hsupportB hk hA0 hB0 hR haar_zonal_law_checked

theorem root_physical_filtered_signal
    (rhoA rhoB : ℝ → ℝ)
    (mu eta R supportA supportB a b : ℝ) (l : Fin 5)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hmu : 0 ≤ mu) (heta : 0 ≤ eta)
    (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R) :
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
        Real.exp (-rootScreeningRate mu eta l * R) :=
  root_physical_filtered_signal_of_haar_zonal
    rhoA rhoB mu eta R supportA supportB a b l hA hB hnormA hnormB
    hsupportA hsupportB hmu heta hA0 hB0 hR haar_zonal_law_checked

end Continuance.SourcePairFiltering
