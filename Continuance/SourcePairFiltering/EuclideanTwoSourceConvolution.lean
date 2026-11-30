import Continuance.SourcePairFiltering.EuclideanShellFactorization
import Mathlib.Tactic

/-!
# Physical two-source convolution and its angular bridge

This nested spatial integral uses the actual three-dimensional Yukawa kernel
and two spherical density functions. The conditional theorem below identifies
the one Haar-shell identity needed to factor the exterior response.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- Nested three-dimensional interaction of spherical source densities at a
separation along the chosen axis. The source variables are Euclidean points. -/
noncomputable def twoSphericalDensityConvolution
    (rhoA rhoB : ℝ → ℝ) (kappa R : ℝ) : ℝ :=
  ∫ y : EuclideanThree, rhoB ‖y‖ *
    sphericalDensityConvolution rhoA kappa (R • verticalAxis - y)

/-- The nested definition is the literal two-centre spatial Yukawa integral,
with physical source displacement `x + y` relative to the centre separation. -/
theorem two_spherical_density_convolution_spatial
    (rhoA rhoB : ℝ → ℝ) (kappa R : ℝ) :
    twoSphericalDensityConvolution rhoA rhoB kappa R =
      ∫ y : EuclideanThree, ∫ x : EuclideanThree,
        rhoA ‖x‖ * rhoB ‖y‖ *
          euclideanYukawaKernel kappa (R • verticalAxis) (x + y) := by
  unfold twoSphericalDensityConvolution sphericalDensityConvolution
  congr 1
  funext y
  rw [← integral_const_mul]
  congr 1
  funext x
  have hdisplacement : (R • verticalAxis - y) - x =
      R • verticalAxis - (x + y) := by abel
  unfold euclideanYukawaKernel
  rw [hdisplacement]
  ring

/-- Reflection of either spherical source coordinate gives the conventional
centre-plus-offset minus source-point form of the same two-centre integral. -/
theorem two_spherical_density_convolution_standard_displacement
    (rhoA rhoB : ℝ → ℝ) (kappa R : ℝ) :
    twoSphericalDensityConvolution rhoA rhoB kappa R =
      ∫ y : EuclideanThree, ∫ x : EuclideanThree,
        rhoB ‖y‖ * rhoA ‖x‖ *
          euclideanYukawaKernel kappa (R • verticalAxis + y) x := by
  let negIso : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree :=
    LinearIsometryEquiv.neg ℝ
  let g : EuclideanThree → ℝ := fun y =>
    rhoB ‖y‖ * sphericalDensityConvolution rhoA kappa (R • verticalAxis - y)
  have hneg := negIso.measurePreserving.integral_comp
    negIso.toHomeomorph.measurableEmbedding g
  have hpoint (y : EuclideanThree) :
      g (negIso y) =
        rhoB ‖y‖ * sphericalDensityConvolution rhoA kappa
          (R • verticalAxis + y) := by
    simp [g, negIso]
  unfold twoSphericalDensityConvolution
  change (∫ y : EuclideanThree, g y) = _
  rw [← hneg]
  simp_rw [hpoint]
  congr 1
  funext y
  unfold sphericalDensityConvolution
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- Exterior separation makes the actual two-source spatial integrand
integrable under compact support and unit normalization. -/
theorem two_spherical_density_integrable
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R) :
    Integrable (fun p : EuclideanThree × EuclideanThree =>
      rhoB ‖p.1‖ * rhoA ‖p.2‖ *
        euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2)
      ((volume : Measure EuclideanThree).prod volume) := by
  let gap := R - (supportA + supportB)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hRpos : 0 < R := by linarith
  have haxial : ‖R • verticalAxis‖ = R := by
    simp [norm_smul, vertical_axis_unit, abs_of_pos hRpos]
  have hprod : Integrable (fun p : EuclideanThree × EuclideanThree =>
      rhoB ‖p.1‖ * rhoA ‖p.2‖)
      ((volume : Measure EuclideanThree).prod volume) :=
    (spherical_density_integrable_of_normalized rhoB hnormB).mul_prod
      (spherical_density_integrable_of_normalized rhoA hnormA)
  have hmajorant : Integrable (fun p : EuclideanThree × EuclideanThree =>
      (1 / gap) * ‖rhoB ‖p.1‖ * rhoA ‖p.2‖‖)
      ((volume : Measure EuclideanThree).prod volume) :=
    hprod.norm.const_mul _
  have hmeas : Measurable (fun p : EuclideanThree × EuclideanThree =>
      rhoB ‖p.1‖ * rhoA ‖p.2‖ *
        euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2) := by
    unfold euclideanYukawaKernel
    fun_prop
  apply Integrable.mono' hmajorant hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    by_cases hy : ‖p.1‖ ≤ supportB
    · by_cases hx : ‖p.2‖ ≤ supportA
      · have hsource : ‖p.2 - p.1‖ ≤ supportA + supportB := by
          linarith [norm_sub_le p.2 p.1]
        have hkernel : euclideanYukawaKernel kappa
            (R • verticalAxis + p.1) p.2 =
            euclideanYukawaKernel kappa (R • verticalAxis) (p.2 - p.1) := by
          unfold euclideanYukawaKernel
          have hdisplacement : (R • verticalAxis + p.1) - p.2 =
              R • verticalAxis - (p.2 - p.1) := by abel
          rw [hdisplacement]
        have hexteriorCombined : supportA + supportB <
            ‖R • verticalAxis‖ := by
          rw [haxial]
          exact hR
        obtain ⟨hkn, hkb⟩ := exterior_yukawa_kernel_bound hk hsource
          hexteriorCombined
        rw [← hkernel] at hkn hkb
        calc
          ‖rhoB ‖p.1‖ * rhoA ‖p.2‖ *
              euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2‖ =
              ‖rhoB ‖p.1‖ * rhoA ‖p.2‖‖ *
                euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2 := by
                  simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg hkn]
          _ ≤ ‖rhoB ‖p.1‖ * rhoA ‖p.2‖‖ * (1 / gap) := by
            apply mul_le_mul_of_nonneg_left
            · simpa [gap, haxial] using hkb
            · exact norm_nonneg _
          _ = (1 / gap) * ‖rhoB ‖p.1‖ * rhoA ‖p.2‖‖ := by ring
      · have hz : rhoA ‖p.2‖ = 0 := hsupportA _ (lt_of_not_ge hx)
        simp [hz]
    · have hz : rhoB ‖p.1‖ = 0 := hsupportB _ (lt_of_not_ge hy)
      simp [hz])

/-- Fubini identifies the nested physical convolution with a single
Lebesgue product-measure integral over both Euclidean source points. -/
theorem two_spherical_density_convolution_product_integral
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R) :
    twoSphericalDensityConvolution rhoA rhoB kappa R =
      ∫ p : EuclideanThree × EuclideanThree,
        rhoB ‖p.1‖ * rhoA ‖p.2‖ *
          euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2
        ∂((volume : Measure EuclideanThree).prod volume) := by
  rw [two_spherical_density_convolution_standard_displacement]
  exact (integral_prod _ (two_spherical_density_integrable rhoA rhoB kappa
    supportA supportB R hA hB hnormA hnormB hsupportA hsupportB hk hA0 hB0 hR)).symm

/-- The single missing angular proposition, stated for each positive-radius
source shell outside an axial observation. -/
def ExteriorHaarYukawaShellLaw (kappa : ℝ) : Prop :=
  ∀ R r : ℝ, 0 < r → r < R →
    (∫ n : sphere (0 : EuclideanThree) 1,
      euclideanYukawaKernel kappa (R • verticalAxis) (r • n.1)
        ∂(volume : Measure EuclideanThree).toSphere) =
      4 * Real.pi * (Real.exp (-kappa * R) / R) *
        sphericalFormKernel kappa r

/-- The continuous-zonal Haar measure theorem supplies the needed Yukawa
shell identity at every exterior radius. -/
theorem exterior_haar_yukawa_shell_of_zonal
    (hZonal : HaarZonalLaw) {kappa : ℝ} (hk : 0 ≤ kappa) :
    ExteriorHaarYukawaShellLaw kappa := by
  intro R r hr hR
  exact haar_zonal_yukawa_shell hZonal hk hr hR

/-- If the Haar shell law holds, nonoverlapping normalized spatial sources
have the exact product form factor in their actual nested convolution. -/
theorem two_spherical_density_factorization_of_haar_shell
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R)
    (hshell : ExteriorHaarYukawaShellLaw kappa) :
    twoSphericalDensityConvolution rhoA rhoB kappa R =
      Real.exp (-kappa * R) / R *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rhoA ‖x‖) (fun x => ‖x‖) kappa *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun y => rhoB ‖y‖) (fun y => ‖y‖) kappa := by
  let axial := R • verticalAxis
  let formA := spatialFormFactor (volume : Measure EuclideanThree)
    (fun x => rhoA ‖x‖) (fun x => ‖x‖) kappa
  let formB := spatialFormFactor (volume : Measure EuclideanThree)
    (fun x => rhoB ‖x‖) (fun x => ‖x‖) kappa
  have hRpos : 0 < R := by linarith
  have haxial : ‖axial‖ = R := by
    simp [axial, norm_smul, vertical_axis_unit, abs_of_pos hRpos]
  have hBexterior : supportB < ‖axial‖ := by
    rw [haxial]
    linarith
  have houter : sphericalDensityConvolution rhoB kappa axial =
      Real.exp (-kappa * R) / R * formB := by
    have h := physical_one_source_factorization_of_axial_haar_shell
      rhoB kappa supportB axial hB hnormB hsupportB hk hBexterior
      (by
        intro r hr hrs
        have hrl : r < R := by linarith
        simpa [haxial, axial] using hshell R r hr hrl)
    simpa [formB, haxial] using h
  have hinner (y : EuclideanThree) (hy : ‖y‖ ≤ supportB) :
      sphericalDensityConvolution rhoA kappa (axial - y) =
        euclideanYukawaKernel kappa axial y * formA := by
    have hdist := norm_sub_norm_le axial y
    have hexterior : supportA < ‖axial - y‖ := by
      rw [haxial] at hdist
      linarith
    have h := physical_one_source_factorization_of_axial_haar_shell
      rhoA kappa supportA (axial - y) hA hnormA hsupportA hk hexterior
      (by
        intro r hr hrs
        have hrl : r < ‖axial - y‖ := by linarith
        simpa using hshell ‖axial - y‖ r hr hrl)
    simpa [formA, euclideanYukawaKernel] using h
  unfold twoSphericalDensityConvolution
  calc
    (∫ y : EuclideanThree,
        rhoB ‖y‖ * sphericalDensityConvolution rhoA kappa (axial - y)) =
        ∫ y : EuclideanThree,
          (rhoB ‖y‖ * euclideanYukawaKernel kappa axial y) * formA := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : ‖y‖ ≤ supportB
      · rw [hinner y hy]
        ring
      · have hzero : rhoB ‖y‖ = 0 := hsupportB _ (lt_of_not_ge hy)
        simp [hzero]
    _ = sphericalDensityConvolution rhoB kappa axial * formA := by
      rw [integral_mul_const]
      rfl
    _ = _ := by
      rw [houter]
      dsimp [formA, formB]
      ring

/-- The full product-measure spatial interaction has the source's two-form-
factor formula once the stated Haar shell law is supplied. The law remains an
open obligation; this theorem does not mark PUB04 Theorem 6.2 complete. -/
theorem physical_two_source_product_factorization_of_haar_shell
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R)
    (hshell : ExteriorHaarYukawaShellLaw kappa) :
    (∫ p : EuclideanThree × EuclideanThree,
        rhoB ‖p.1‖ * rhoA ‖p.2‖ *
          euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2
        ∂((volume : Measure EuclideanThree).prod volume)) =
      Real.exp (-kappa * R) / R *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rhoA ‖x‖) (fun x => ‖x‖) kappa *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun y => rhoB ‖y‖) (fun y => ‖y‖) kappa := by
  rw [← two_spherical_density_convolution_product_integral rhoA rhoB kappa
    supportA supportB R hA hB hnormA hnormB hsupportA hsupportB hk hA0 hB0 hR]
  exact two_spherical_density_factorization_of_haar_shell rhoA rhoB kappa
    supportA supportB R hA hB hnormA hnormB hsupportA hsupportB hk hA0 hB0 hR hshell

/-- The actual product-measure two-centre formula follows from the pure
angular measure identity `HaarZonalLaw`, proved in HaarZonalPushforward.lean. -/
theorem physical_two_source_product_factorization_of_haar_zonal
    (rhoA rhoB : ℝ → ℝ) (kappa supportA supportB R : ℝ)
    (hA : Measurable rhoA) (hB : Measurable rhoB)
    (hnormA : (∫ x : EuclideanThree, rhoA ‖x‖) = 1)
    (hnormB : (∫ y : EuclideanThree, rhoB ‖y‖) = 1)
    (hsupportA : ∀ r, supportA < r → rhoA r = 0)
    (hsupportB : ∀ r, supportB < r → rhoB r = 0)
    (hk : 0 ≤ kappa) (hA0 : 0 ≤ supportA) (hB0 : 0 ≤ supportB)
    (hR : supportA + supportB < R) (hZonal : HaarZonalLaw) :
    (∫ p : EuclideanThree × EuclideanThree,
        rhoB ‖p.1‖ * rhoA ‖p.2‖ *
          euclideanYukawaKernel kappa (R • verticalAxis + p.1) p.2
        ∂((volume : Measure EuclideanThree).prod volume)) =
      Real.exp (-kappa * R) / R *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun x => rhoA ‖x‖) (fun x => ‖x‖) kappa *
        spatialFormFactor (volume : Measure EuclideanThree)
          (fun y => rhoB ‖y‖) (fun y => ‖y‖) kappa :=
  physical_two_source_product_factorization_of_haar_shell rhoA rhoB kappa
    supportA supportB R hA hB hnormA hnormB hsupportA hsupportB hk hA0 hB0 hR
    (exterior_haar_yukawa_shell_of_zonal hZonal hk)

end Continuance.SourcePairFiltering
