import Continuance.SourcePairFiltering.EuclideanAngularDistance
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Rotation invariance of the physical spherical-density convolution

The physical convolution is defined as a three-dimensional Lebesgue
integral. These lemmas show that any real linear isometry preserves its
value when the source density depends only on radius.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

noncomputable def euclideanYukawaKernel (kappa : ℝ)
    (observation source : EuclideanThree) : ℝ :=
  Real.exp (-kappa * ‖observation - source‖) / ‖observation - source‖

noncomputable def sphericalDensityConvolution
    (rho : ℝ → ℝ) (kappa : ℝ) (observation : EuclideanThree) : ℝ :=
  ∫ source : EuclideanThree,
    rho ‖source‖ * euclideanYukawaKernel kappa observation source

theorem euclidean_yukawa_isometry
    (f : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree)
    (kappa : ℝ) (observation source : EuclideanThree) :
    euclideanYukawaKernel kappa (f observation) (f source) =
      euclideanYukawaKernel kappa observation source := by
  unfold euclideanYukawaKernel
  rw [← map_sub, f.norm_map]

/-- The actual three-dimensional convolution of a spherical density is
invariant when the observation direction is rotated by a linear isometry. -/
theorem spherical_density_convolution_isometry
    (f : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree)
    (rho : ℝ → ℝ) (kappa : ℝ) (observation : EuclideanThree) :
    sphericalDensityConvolution rho kappa (f observation) =
      sphericalDensityConvolution rho kappa observation := by
  let g : EuclideanThree → ℝ := fun source =>
    rho ‖source‖ * euclideanYukawaKernel kappa (f observation) source
  have hmap := f.measurePreserving.integral_comp
    f.toHomeomorph.measurableEmbedding g
  change (∫ source : EuclideanThree, g source) =
    sphericalDensityConvolution rho kappa observation
  rw [← hmap]
  unfold sphericalDensityConvolution
  congr 1
  funext source
  simp [g, euclidean_yukawa_isometry]

/-- Every observation can be reflected to the third coordinate axis,
with its distance from the origin preserved. Thus the physical convolution
depends only on observation radius, without a preferred axis. -/
theorem spherical_density_convolution_axial
    (rho : ℝ → ℝ) (kappa : ℝ) (observation : EuclideanThree) :
    sphericalDensityConvolution rho kappa observation =
      sphericalDensityConvolution rho kappa
        (‖observation‖ • verticalAxis) := by
  let axial := ‖observation‖ • verticalAxis
  have hnorm : ‖observation‖ = ‖axial‖ := by
    simp [axial, norm_smul, vertical_axis_unit]
  let f : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree :=
    (ℝ ∙ (observation - axial))ᗮ.reflection
  have hf : f observation = axial := Submodule.reflection_sub hnorm
  simpa [hf, axial] using
    (spherical_density_convolution_isometry f rho kappa observation).symm

end Continuance.SourcePairFiltering
