import Continuance.SourcePairFiltering.GreenSphereAngularIdentity
import Mathlib.Tactic

/-!
# PUB04: the scalar weak integrand on the positive radius half-line

The physical angular identity identifies the radial weak Yukawa integrand
with the spherical mean of the actual spatial Laplacian. An explicit
continuous extension cancels its apparent `1/r` singularity and proves
positive-half-line integrability using the spatial test's outer cutoff.
-/

namespace Continuance.SourcePairFiltering
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
theorem green_spherical_weak_integrand_spatial
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa r : ℝ) (hr : 0 < r) :
    yukawaRadialWeakIntegrand kappa
      (greenSphericalMean φ) (greenSphericalMeanFirst φ)
      (greenSphericalMeanSecond φ) r =
    r ^ 2 * yukawaRadial kappa r *
      (greenSphericalMean (greenTestLaplacian φ) r -
        kappa ^ 2 * greenSphericalMean φ r) := by
  rw [green_spherical_mean_laplacian_identity φ r hr]
  unfold yukawaRadialWeakIntegrand
  ring

open MeasureTheory Set Metric
noncomputable def greenScalarWeakExtended
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa r : ℝ) : ℝ :=
  r * Real.exp (-kappa * r) *
    (greenSphericalMean (greenTestLaplacian φ) r -
      kappa ^ 2 * greenSphericalMean φ r)

theorem green_spherical_weak_integrand_eq_extended
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa r : ℝ) (hr : 0 < r) :
    yukawaRadialWeakIntegrand kappa
      (greenSphericalMean φ) (greenSphericalMeanFirst φ)
      (greenSphericalMeanSecond φ) r = greenScalarWeakExtended φ kappa r := by
  rw [green_spherical_weak_integrand_spatial φ kappa r hr]
  unfold greenScalarWeakExtended yukawaRadial
  field_simp [ne_of_gt hr]

theorem green_scalar_weak_extended_continuous
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) : Continuous (greenScalarWeakExtended φ kappa) := by
  have hc (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤) :
      Continuous (greenSphericalMean ψ) := by
    rw [continuous_iff_continuousAt]
    intro r
    exact (green_spherical_mean_hasDerivAt ψ r).continuousAt
  unfold greenScalarWeakExtended
  fun_prop

theorem green_scalar_weak_extended_integrableOn_positive
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) :
    IntegrableOn (greenScalarWeakExtended φ kappa) (Ioi (0 : ℝ)) volume := by
  obtain ⟨b1, hb1, h1⟩ := green_spherical_mean_outer_support φ
  obtain ⟨b2, hb2, h2⟩ := green_spherical_mean_outer_support (greenTestLaplacian φ)
  let b : ℝ := max b1 b2
  have hc := green_scalar_weak_extended_continuous φ kappa
  have hi : IntegrableOn (greenScalarWeakExtended φ kappa) (Icc 0 b) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro r hr
  have hbr : b < r := lt_of_not_ge (by
    intro hle
    exact hr.2 ⟨le_of_lt hr.1, hle⟩)
  have hz1 := (h1 r (le_trans (le_max_left b1 b2) (le_of_lt hbr))).1
  have hz2 := (h2 r (le_trans (le_max_right b1 b2) (le_of_lt hbr))).1
  simp [greenScalarWeakExtended, hz1, hz2]

theorem green_spherical_weak_integrableOn_positive
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (kappa : ℝ) :
    IntegrableOn
      (yukawaRadialWeakIntegrand kappa
        (greenSphericalMean φ) (greenSphericalMeanFirst φ)
        (greenSphericalMeanSecond φ))
      (Ioi (0 : ℝ)) volume := by
  apply (green_scalar_weak_extended_integrableOn_positive φ kappa).congr_fun
    (s := Ioi (0 : ℝ))
  · intro r hr
    exact (green_spherical_weak_integrand_eq_extended φ kappa r hr).symm
  · exact measurableSet_Ioi
end Continuance.SourcePairFiltering
