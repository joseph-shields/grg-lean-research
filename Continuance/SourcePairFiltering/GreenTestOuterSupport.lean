import Continuance.SourcePairFiltering.GreenSphericalSecond
import Mathlib.Tactic

/-!
# PUB04: outer support of the spherical test profile

A compactly supported spatial test gives a spherical mean and its first two
radial derivatives that vanish beyond one finite positive radius. This
supplies the outer boundary premise of the checked radial Green weak identity.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- A smooth compactly supported spatial test has one positive radius
beyond which the normalized sphere mean and its first two derivatives vanish. -/
theorem green_spherical_mean_outer_support
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, b ≤ r →
      greenSphericalMean φ r = 0 ∧
      greenSphericalMeanFirst φ r = 0 ∧
      greenSphericalMeanSecond φ r = 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball
    (0 : EuclideanThree)
  let b : ℝ := max R 1
  have hb : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right R 1)
  refine ⟨b, hb, ?_⟩
  intro r hr
  have hrpos : 0 < r := lt_of_lt_of_le hb hr
  have hzero (n : sphere (0 : EuclideanThree) 1) :
      φ (r • n.1) = 0 ∧
      (fderiv ℝ φ (r • n.1)) n.1 = 0 ∧
      (greenSpatialHessian φ (r • n.1) n.1) n.1 = 0 := by
    have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    have hnorm : ‖r • n.1‖ = r := by
      simp [norm_smul, abs_of_pos hrpos, hn]
    have hx : r • n.1 ∉ tsupport (φ : EuclideanThree → ℝ) := by
      intro hx
      have hm := hR hx
      rw [mem_ball, dist_zero_right, hnorm] at hm
      have : R ≤ r := le_trans (le_max_left R 1) hr
      linarith
    have hφ : φ (r • n.1) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hf : fderiv ℝ φ (r • n.1) = 0 := fderiv_of_notMem_tsupport ℝ hx
    have hx1 : r • n.1 ∉ tsupport (fderiv ℝ φ) :=
      fun h => hx (tsupport_fderiv_subset ℝ h)
    have hsecond : greenSpatialHessian φ (r • n.1) = 0 := by
      change fderiv ℝ (fderiv ℝ φ) (r • n.1) = 0
      exact fderiv_of_notMem_tsupport ℝ hx1
    exact ⟨hφ, by rw [hf, zero_apply], by rw [hsecond, zero_apply, zero_apply]⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold greenSphericalMean
    simp_rw [fun n => (hzero n).1]
    simp
  · unfold greenSphericalMeanFirst
    simp_rw [fun n => (hzero n).2.1]
    simp
  · unfold greenSphericalMeanSecond
    simp_rw [fun n => (hzero n).2.2]
    simp

end Continuance.SourcePairFiltering
