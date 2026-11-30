import Continuance.SourcePairFiltering.EuclideanSourceIntegrability
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar decomposition for a general three-dimensional integrand

This module transfers an integrable spatial function to Mathlib's radial and
Haar-sphere product measure. It does not identify the Haar-sphere measure with
the manuscript's coordinate solid-angle integral.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The three-dimensional spatial integral as an exact integral over a sphere
and a positive radius. -/
theorem euclidean_three_polar_product_integral
    (f : EuclideanThree → ℝ) :
    (∫ x : EuclideanThree, f x) =
      ∫ p : (sphere (0 : EuclideanThree) 1) × Set.Ioi (0 : ℝ),
        f ((homeomorphUnitSphereProd EuclideanThree).symm p) ∂
        ((volume : Measure EuclideanThree).toSphere.prod
          (Measure.volumeIoiPow 2)) := by
  calc
    (∫ x : EuclideanThree, f x) =
        ∫ x : ({(0 : EuclideanThree)}ᶜ : Set EuclideanThree),
          f x.1 ∂((volume : Measure EuclideanThree).comap (↑)) := by
            rw [integral_subtype_comap (measurableSet_singleton _).compl f,
              restrict_compl_singleton]
    _ = ∫ p : (sphere (0 : EuclideanThree) 1) × Set.Ioi (0 : ℝ),
          f ((homeomorphUnitSphereProd EuclideanThree).symm p) ∂
          ((volume : Measure EuclideanThree).toSphere.prod
            (Measure.volumeIoiPow 2)) := by
          have h := (volume : Measure EuclideanThree).measurePreserving_homeomorphUnitSphereProd.integral_comp
            (Homeomorph.measurableEmbedding _)
            (f ∘ Subtype.val ∘ (homeomorphUnitSphereProd EuclideanThree).symm)
          simpa only [Function.comp_def, Homeomorph.symm_apply_apply,
            finrank_euclideanSpace_fin, Nat.reduceSub] using h

/-- Fubini form of the three-dimensional polar integral. The integrability
premise ensures that the iterated integral is justified. -/
theorem euclidean_three_polar_iterated_integral
    (f : EuclideanThree → ℝ)
    (hf : Integrable f (volume : Measure EuclideanThree)) :
    (∫ x : EuclideanThree, f x) =
      ∫ r : Set.Ioi (0 : ℝ),
        ∫ n : sphere (0 : EuclideanThree) 1,
          f (r.1 • n.1) ∂(volume : Measure EuclideanThree).toSphere
        ∂Measure.volumeIoiPow 2 := by
  let g : (sphere (0 : EuclideanThree) 1) × Set.Ioi (0 : ℝ) → ℝ :=
    fun p => f ((homeomorphUnitSphereProd EuclideanThree).symm p)
  have hcomap : Integrable
      (fun x : ({(0 : EuclideanThree)}ᶜ : Set EuclideanThree) => f x.1)
      ((volume : Measure EuclideanThree).comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0 : EuclideanThree)).compl).1 hf.integrableOn
  have hprod : Integrable g
      ((volume : Measure EuclideanThree).toSphere.prod
        (Measure.volumeIoiPow 2)) := by
    have h := (volume : Measure EuclideanThree).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
        (Homeomorph.measurableEmbedding _) (g := g)
    have hsource : Integrable
        (g ∘ (homeomorphUnitSphereProd EuclideanThree))
        ((volume : Measure EuclideanThree).comap (↑)) := by
      simpa only [g, Function.comp_def, Homeomorph.symm_apply_apply] using hcomap
    simpa only [finrank_euclideanSpace_fin, Nat.reduceSub] using h.mp hsource
  rw [euclidean_three_polar_product_integral f]
  have hFubini := integral_prod_symm g hprod
  simpa only [g, homeomorphUnitSphereProd_symm_apply_coe] using hFubini

/-- The paper's physical spherical-density Yukawa convolution written as a
genuine radial and Haar-sphere integral. -/
theorem spherical_density_convolution_polar
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_integrable : Integrable
      (fun source : EuclideanThree => rho ‖source‖) volume)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    sphericalDensityConvolution rho kappa observation =
      ∫ r : Set.Ioi (0 : ℝ),
        ∫ n : sphere (0 : EuclideanThree) 1,
          rho r.1 * euclideanYukawaKernel kappa observation (r.1 • n.1)
            ∂(volume : Measure EuclideanThree).toSphere
        ∂Measure.volumeIoiPow 2 := by
  have hconv := spherical_density_convolution_integrable_of_integrable
    rho kappa support observation hrho hrho_integrable hrho_support hk hexterior
  have hpolar := euclidean_three_polar_iterated_integral
    (fun source : EuclideanThree =>
      rho ‖source‖ * euclideanYukawaKernel kappa observation source) hconv
  have hnorm (r : Set.Ioi (0 : ℝ))
      (n : sphere (0 : EuclideanThree) 1) : ‖r.1 • n.1‖ = r.1 := by
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    simp [norm_smul, abs_of_pos r.2.out, hn]
  unfold sphericalDensityConvolution
  convert hpolar using 1
  apply integral_congr_ae
  filter_upwards with r
  apply integral_congr_ae
  filter_upwards with n
  rw [hnorm]

/-- Mathlib's positive-radius measure in three dimensions is the concrete
Lebesgue weight `r² dr`. -/
theorem positive_radius_square_weight (g : ℝ → ℝ) :
    (∫ r : Set.Ioi (0 : ℝ), g r.1 ∂Measure.volumeIoiPow 2) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop :
    Measurable (fun r : Set.Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ 2)))]
  rw [integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => Real.toNNReal (r ^ 2) • g r)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r)]

/-- The actual exterior physical convolution has the manuscript's `r² dr`
weight and an unevaluated Haar-sphere angular average. -/
theorem spherical_density_convolution_radial_haar
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_integrable : Integrable
      (fun source : EuclideanThree => rho ‖source‖) volume)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    sphericalDensityConvolution rho kappa observation =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
        (∫ n : sphere (0 : EuclideanThree) 1,
          rho r * euclideanYukawaKernel kappa observation (r • n.1)
            ∂(volume : Measure EuclideanThree).toSphere) := by
  rw [spherical_density_convolution_polar rho kappa support observation
    hrho hrho_integrable hrho_support hk hexterior]
  exact positive_radius_square_weight (fun r : ℝ =>
    ∫ n : sphere (0 : EuclideanThree) 1,
      rho r * euclideanYukawaKernel kappa observation (r • n.1)
        ∂(volume : Measure EuclideanThree).toSphere)

/-- Pulling the spherical density outside the angular integral makes the
remaining Haar angular identity the exact next obligation. -/
theorem spherical_density_convolution_radial_haar_factored
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_integrable : Integrable
      (fun source : EuclideanThree => rho ‖source‖) volume)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    sphericalDensityConvolution rho kappa observation =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * rho r *
        (∫ n : sphere (0 : EuclideanThree) 1,
          euclideanYukawaKernel kappa observation (r • n.1)
            ∂(volume : Measure EuclideanThree).toSphere) := by
  rw [spherical_density_convolution_radial_haar rho kappa support observation
    hrho hrho_integrable hrho_support hk hexterior]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp
  rw [integral_const_mul]
  ring

/-- The paper's normalized source assumptions give the explicit weighted
radial-Haar formula without a separate integrability premise. -/
theorem spherical_density_convolution_radial_haar_of_normalized
    (rho : ℝ → ℝ) (kappa support : ℝ) (observation : EuclideanThree)
    (hrho : Measurable rho)
    (hrho_normalized :
      (∫ source : EuclideanThree, rho ‖source‖) = 1)
    (hrho_support : ∀ r, support < r → rho r = 0)
    (hk : 0 ≤ kappa) (hexterior : support < ‖observation‖) :
    sphericalDensityConvolution rho kappa observation =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * rho r *
        (∫ n : sphere (0 : EuclideanThree) 1,
          euclideanYukawaKernel kappa observation (r • n.1)
            ∂(volume : Measure EuclideanThree).toSphere) :=
  spherical_density_convolution_radial_haar_factored rho kappa support observation
    hrho (spherical_density_integrable_of_normalized rho hrho_normalized)
    hrho_support hk hexterior

end Continuance.SourcePairFiltering
