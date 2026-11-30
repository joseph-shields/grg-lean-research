import Continuance.SourcePairFiltering.GreenSphereIsometry
import Mathlib.Tactic

/-!
# PUB04: variations of the physical sphere integral along isometries

The physical sphere measure is invariant under every Euclidean linear isometry.
Differentiation under its finite integral then forces the averaged first and
second variations along a differentiable isometry path to vanish. Explicit
local dominating bounds are retained as premises for coordinate rotations.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Set Filter

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : E3) 1

private theorem green_sphere_cont_integrable (f : S3 → ℝ) (hf : Continuous f) :
    Integrable f ((volume : Measure E3).toSphere) := by
  have hi := hf.continuousOn.integrableOn_compact
    (μ := (volume : Measure E3).toSphere)
    (show IsCompact (Set.univ : Set S3) from isCompact_univ)
  simpa only [integrableOn_univ] using hi

/-- The average first variation of a smooth compactly supported spatial test
along any differentiable path of Euclidean linear isometries is zero, once a
local integrable bound on the derivative is supplied. -/
theorem green_sphere_isometry_path_first_variation_zero
    (e : ℝ → E3 ≃ₗᵢ[ℝ] E3)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r t : ℝ) (v : ℝ → S3 → E3)
    (he : ∀ u n, HasDerivAt (fun s => e s n.1) (v u n) u)
    (hv : ∀ u, Continuous (v u))
    (hbound : ∃ C : ℝ, ∀ u ∈ Set.Icc (t - 1) (t + 1), ∀ n : S3,
      ‖(fderiv ℝ φ (r • e u n.1)) (r • v u n)‖ ≤ C) :
    (∫ n : S3, (fderiv ℝ φ (r • e t n.1)) (r • v t n)
      ∂((volume : Measure E3).toSphere)) = 0 := by
  obtain ⟨C, hC⟩ := hbound
  have hs : Set.Ioo (t - 1) (t + 1) ∈ nhds t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF : HasDerivAt
      (fun u : ℝ => ∫ n : S3, φ (r • e u n.1)
        ∂((volume : Measure E3).toSphere))
      (∫ n : S3, (fderiv ℝ φ (r • e t n.1)) (r • v t n)
        ∂((volume : Measure E3).toSphere)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (α := S3) (μ := (volume : Measure E3).toSphere)
      (𝕜 := ℝ) (E := ℝ)
      (F := fun u n => φ (r • e u n.1))
      (F' := fun u n => (fderiv ℝ φ (r • e u n.1)) (r • v u n))
      (s := Set.Ioo (t - 1) (t + 1))
      (bound := fun _ => C) hs
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall (fun u => by
        have hc : Continuous (fun n : S3 => φ (r • e u n.1)) :=
          φ.continuous.comp (by fun_prop)
        exact hc.measurable.aestronglyMeasurable)
    · apply green_sphere_cont_integrable
      exact φ.continuous.comp (by fun_prop)
    · have hc : Continuous (fun n : S3 =>
          (fderiv ℝ φ (r • e t n.1)) (r • v t n)) := by
        exact (((φ.contDiff.continuous_fderiv (by simp)).comp
          (by fun_prop : Continuous (fun n : S3 => r • e t n.1))).clm_apply
          ((hv t).const_smul r))
      exact hc.measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun n u hu =>
        hC u ⟨le_of_lt hu.1, le_of_lt hu.2⟩ n)
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun n u _ => by
        have hpath : HasDerivAt (fun s : ℝ => r • e s n.1) (r • v u n) u :=
          (he u n).const_smul r
        have hd : DifferentiableAt ℝ φ (r • e u n.1) :=
          (φ.contDiff.differentiable (by simp)).differentiableAt
        simpa only [Function.comp_def] using
          hd.hasFDerivAt.comp_hasDerivAt u hpath)
  have hEq : (fun u : ℝ => ∫ n : S3, φ (r • e u n.1)
        ∂((volume : Measure E3).toSphere)) =
      (fun _ : ℝ => ∫ n : S3, φ (r • n.1)
        ∂((volume : Measure E3).toSphere)) := by
    funext u
    exact green_sphere_spatial_integral_isometry (e u) φ r
  rw [hEq] at hF
  simpa only [deriv_const] using hF.deriv.symm

/-- The averaged second variation also vanishes. Its integrand is the
spatial Hessian on the path velocity twice, plus the spatial gradient on the
path acceleration. Local bounds justify both differentiations under the
finite physical sphere integral. -/
theorem green_sphere_isometry_path_second_variation_zero
    (e : ℝ → E3 ≃ₗᵢ[ℝ] E3)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (r t : ℝ) (v a : ℝ → S3 → E3)
    (he : ∀ u n, HasDerivAt (fun s => e s n.1) (v u n) u)
    (hvderiv : ∀ u n, HasDerivAt (fun s => v s n) (a u n) u)
    (hv : ∀ u, Continuous (v u))
    (ha : ∀ u, Continuous (a u))
    (hfirstBound : ∀ u, ∃ C : ℝ, ∀ s ∈ Set.Icc (u - 1) (u + 1), ∀ n : S3,
      ‖(fderiv ℝ φ (r • e s n.1)) (r • v s n)‖ ≤ C)
    (hsecondBound : ∃ C : ℝ, ∀ u ∈ Set.Icc (t - 1) (t + 1), ∀ n : S3,
      ‖((greenSpatialHessian φ (r • e u n.1))
          (r • v u n)) (r • v u n) +
        (fderiv ℝ φ (r • e u n.1)) (r • a u n)‖ ≤ C) :
    (∫ n : S3,
      ((greenSpatialHessian φ (r • e t n.1))
          (r • v t n)) (r • v t n) +
        (fderiv ℝ φ (r • e t n.1)) (r • a t n)
      ∂((volume : Measure E3).toSphere)) = 0 := by
  obtain ⟨C, hC⟩ := hsecondBound
  have hs : Set.Ioo (t - 1) (t + 1) ∈ nhds t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF : HasDerivAt
      (fun u : ℝ => ∫ n : S3,
        (fderiv ℝ φ (r • e u n.1)) (r • v u n)
        ∂((volume : Measure E3).toSphere))
      (∫ n : S3,
        ((greenSpatialHessian φ (r • e t n.1))
            (r • v t n)) (r • v t n) +
          (fderiv ℝ φ (r • e t n.1)) (r • a t n)
        ∂((volume : Measure E3).toSphere)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (α := S3) (μ := (volume : Measure E3).toSphere)
      (𝕜 := ℝ) (E := ℝ)
      (F := fun u n => (fderiv ℝ φ (r • e u n.1)) (r • v u n))
      (F' := fun u n =>
        ((greenSpatialHessian φ (r • e u n.1))
            (r • v u n)) (r • v u n) +
          (fderiv ℝ φ (r • e u n.1)) (r • a u n))
      (s := Set.Ioo (t - 1) (t + 1))
      (bound := fun _ => C) hs
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall (fun u => by
        have hc : Continuous (fun n : S3 =>
          (fderiv ℝ φ (r • e u n.1)) (r • v u n)) := by
          exact (((φ.contDiff.continuous_fderiv (by simp)).comp
            (by fun_prop : Continuous (fun n : S3 => r • e u n.1))).clm_apply
            ((hv u).const_smul r))
        exact hc.measurable.aestronglyMeasurable)
    · apply green_sphere_cont_integrable
      exact (((φ.contDiff.continuous_fderiv (by simp)).comp
        (by fun_prop : Continuous (fun n : S3 => r • e t n.1))).clm_apply
        ((hv t).const_smul r))
    · have hc : Continuous (fun n : S3 =>
        ((greenSpatialHessian φ (r • e t n.1))
            (r • v t n)) (r • v t n) +
          (fderiv ℝ φ (r • e t n.1)) (r • a t n)) := by
        apply Continuous.add
        · exact (((green_test_hessian_continuous φ).comp
            (by fun_prop : Continuous (fun n : S3 => r • e t n.1))).clm_apply
            ((hv t).const_smul r)).clm_apply ((hv t).const_smul r)
        · exact (((φ.contDiff.continuous_fderiv (by simp)).comp
            (by fun_prop : Continuous (fun n : S3 => r • e t n.1))).clm_apply
            ((ha t).const_smul r))
      exact hc.measurable.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun n u hu =>
        hC u ⟨le_of_lt hu.1, le_of_lt hu.2⟩ n)
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun n u _ => by
        have hpath : HasDerivAt (fun s : ℝ => r • e s n.1) (r • v u n) u :=
          (he u n).const_smul r
        have hvpath : HasDerivAt (fun s : ℝ => r • v s n) (r • a u n) u :=
          (hvderiv u n).const_smul r
        have hd : DifferentiableAt ℝ (fderiv ℝ φ) (r • e u n.1) :=
          ((green_test_fderiv_contDiff_two φ).differentiable (by norm_num)).differentiableAt
        have hcomp := hd.hasFDerivAt.comp_hasDerivAt u hpath
        simpa only [greenSpatialHessian,
          Function.comp_def, add_comm] using hcomp.clm_apply hvpath)
  have hzero : (fun u : ℝ => ∫ n : S3,
        (fderiv ℝ φ (r • e u n.1)) (r • v u n)
        ∂((volume : Measure E3).toSphere)) = (fun _ : ℝ => 0) := by
    funext u
    exact green_sphere_isometry_path_first_variation_zero e φ r u v he hv (hfirstBound u)
  rw [hzero] at hF
  simpa only [deriv_const] using hF.deriv.symm

end Continuance.SourcePairFiltering
