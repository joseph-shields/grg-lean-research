import Continuance.SourcePairFiltering.GreenTestLaplacian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Set
open scoped Pointwise

/-!
# PUB04: rotation invariance of the physical unit-sphere measure

The sphere measure is Mathlib's `volume.toSphere`, the same measure used for
Green spherical means. A Euclidean linear isometry acts on the unit sphere.
We prove that it preserves the measure and hence every real-valued sphere
integral. This supplies a geometric input for the still-open angular
Laplacian averaging identity; it does not assert that identity.
-/

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)
private abbrev UnitSphereThree := sphere (0 : EuclideanThree) 1

private noncomputable def greenSphereIso (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) : UnitSphereThree ≃ UnitSphereThree where
  toFun n := ⟨e n.1, by simp⟩
  invFun n := ⟨e.symm n.1, by simp⟩
  left_inv n := Subtype.ext (e.left_inv n.1)
  right_inv n := Subtype.ext (e.right_inv n.1)

private theorem greenSphereIso_continuous (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) : Continuous (greenSphereIso e) := by
  exact (e.continuous.comp continuous_subtype_val).subtype_mk _

private noncomputable def greenSphereHomeo (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) : UnitSphereThree ≃ₜ UnitSphereThree where
  toEquiv := greenSphereIso e
  continuous_toFun := greenSphereIso_continuous e
  continuous_invFun := by
    exact (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem green_sphere_cone_preimage (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) (s : Set UnitSphereThree) :
    e ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) =
      Set.Ioo (0 : ℝ) 1 • ((↑) '' (greenSphereIso e ⁻¹' s)) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨t, ht, y, ⟨n, hn, rfl⟩, heq⟩
    refine ⟨t, ht, e.symm n.1, ?_, ?_⟩
    · refine ⟨⟨e.symm n.1, by simp⟩, ?_, rfl⟩
      change greenSphereIso e ⟨e.symm n.1, _⟩ ∈ s
      simpa [greenSphereIso] using hn
    · apply e.injective
      simpa using heq
  · intro hx
    rcases hx with ⟨t, ht, y, ⟨n, hn, rfl⟩, heq⟩
    have heq' : x = t • n.1 := heq.symm
    change greenSphereIso e n ∈ s at hn
    refine ⟨t, ht, e n.1, ⟨greenSphereIso e n, hn, rfl⟩, ?_⟩
    rw [heq', e.map_smul]

/-- Every Euclidean linear isometry preserves the physical Haar-sphere
measure used in the Green proof package. -/
theorem green_sphere_isometry_measure_preserving (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) :
    MeasurePreserving (greenSphereIso e) ((volume : Measure EuclideanThree).toSphere)
      ((volume : Measure EuclideanThree).toSphere) := by
  have hm : Measurable (greenSphereIso e) := (greenSphereIso_continuous e).measurable
  refine ⟨hm, ?_⟩
  apply Measure.OuterRegular.ext_isOpen
  intro U hU
  have hpre : IsOpen (greenSphereIso e ⁻¹' U) := hU.preimage (greenSphereIso_continuous e)
  have hc : IsOpen (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' U) : Set EuclideanThree) :=
    isOpen_Ioo.smul_sphere (by norm_num) (by simp) hU
  rw [Measure.map_apply hm hU.measurableSet,
    (volume : Measure EuclideanThree).toSphere_apply' hpre.measurableSet,
    (volume : Measure EuclideanThree).toSphere_apply' hU.measurableSet,
    ← green_sphere_cone_preimage e U,
    (e.measurePreserving).measure_preimage hc.measurableSet.nullMeasurableSet]

/-- Sphere integration is unchanged by an isometry, for any real-valued
integrand. -/
theorem green_sphere_integral_isometry (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree) (f : UnitSphereThree → ℝ) :
    (∫ n : UnitSphereThree, f (greenSphereIso e n) ∂((volume : Measure EuclideanThree).toSphere)) =
      ∫ n : UnitSphereThree, f n ∂((volume : Measure EuclideanThree).toSphere) := by
  exact (green_sphere_isometry_measure_preserving e).integral_comp
    (greenSphereHomeo e).measurableEmbedding f

/-- The unnormalized spatial sphere integral is invariant under the same
isometries. This form is convenient for differentiation along rotations. -/
theorem green_sphere_spatial_integral_isometry
    (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree)
    (φ : EuclideanThree → ℝ) (r : ℝ) :
    (∫ n : UnitSphereThree, φ (r • e n.1)
      ∂((volume : Measure EuclideanThree).toSphere)) =
      ∫ n : UnitSphereThree, φ (r • n.1)
        ∂((volume : Measure EuclideanThree).toSphere) := by
  rw [← green_sphere_integral_isometry e (fun n => φ (r • n.1))]
  simp only [greenSphereIso, Equiv.coe_fn_mk]

/-- The actual normalized Green spherical mean is rotation invariant at
every radius, for any spatial function. -/
theorem green_spherical_mean_isometry (e : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree)
    (φ : EuclideanThree → ℝ) (r : ℝ) :
    greenSphericalMean (fun x => φ (e x)) r = greenSphericalMean φ r := by
  unfold greenSphericalMean
  congr 1
  rw [← green_sphere_integral_isometry e (fun n => φ (r • n.1))]
  congr 1
  funext n
  simp only [greenSphereIso, Equiv.coe_fn_mk, e.map_smul]

end Continuance.SourcePairFiltering
