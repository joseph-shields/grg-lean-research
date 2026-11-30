import Continuance.SourcePairFiltering.GreenSphericalDerivative
import Mathlib.Tactic

/-!
# PUB04: second spherical derivative in small steps

The pointwise radial Hessian, compact-interval bound and parameter integral
are separate declarations. This keeps the nested Fréchet derivative explicit.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric Filter

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The nested spatial Fréchet derivative, given an explicit codomain so
later proofs do not repeatedly elaborate its type. -/
noncomputable def greenSpatialHessian
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    EuclideanThree → EuclideanThree →L[ℝ] (EuclideanThree →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ φ)

/-- Smooth compact spatial tests have a twice continuously differentiable
first Fréchet derivative. -/
theorem green_test_fderiv_contDiff_two
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    ContDiff ℝ 2 (fderiv ℝ φ) :=
  φ.contDiff.fderiv_right (m := 2) (by simp)

/-- The actual second Fréchet derivative is continuous. -/
theorem green_test_hessian_continuous
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    Continuous (greenSpatialHessian φ) :=
  (green_test_fderiv_contDiff_two φ).continuous_fderiv (by norm_num)

/-- Twice applying a spatial derivative preserves compact support. -/
theorem green_test_hessian_compactSupport
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    HasCompactSupport (greenSpatialHessian φ) := by
  have hs1 : HasCompactSupport (fderiv ℝ φ) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) φ.hasCompactSupport
  exact HasCompactSupport.fderiv (𝕜 := ℝ) hs1

/-- At every direction and radius, the first radial spatial derivative
has the exact Hessian directional derivative. -/
theorem green_radial_gradient_hasDerivAt
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (n : sphere (0 : EuclideanThree) 1) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (fderiv ℝ φ (t • n.1)) n.1)
      ((greenSpatialHessian φ (r • n.1) n.1) n.1) r := by
  have hsmul : HasDerivAt (fun t : ℝ => t • n.1) n.1 r := by
    simpa using (hasDerivAt_id r).smul_const n.1
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (r • n.1) :=
    ((green_test_fderiv_contDiff_two φ).differentiable (by norm_num)).differentiableAt
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt r hsmul
  simpa only [greenSpatialHessian, Function.comp_def,
    ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ n.1).hasFDerivAt.comp_hasDerivAt r hcomp

/-- For each fixed radius, the radial Hessian is integrable over the
physical unit sphere. -/
theorem green_radial_hessian_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) :
    Integrable (fun n : sphere (0 : EuclideanThree) 1 =>
      (greenSpatialHessian φ (r • n.1) n.1) n.1)
      (volume : Measure EuclideanThree).toSphere := by
  have hc : Continuous (fun n : sphere (0 : EuclideanThree) 1 =>
      (greenSpatialHessian φ (r • n.1) n.1) n.1) := by
    exact (((green_test_hessian_continuous φ).comp
      (by fun_prop : Continuous
        (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).clm_apply
      (by fun_prop : Continuous
        (fun n : sphere (0 : EuclideanThree) 1 => n.1))).clm_apply
      (by fun_prop : Continuous
        (fun n : sphere (0 : EuclideanThree) 1 => n.1))
  have hi := hc.continuousOn.integrableOn_compact
    (μ := (volume : Measure EuclideanThree).toSphere)
    (show IsCompact (Set.univ : Set (sphere (0 : EuclideanThree) 1)) from isCompact_univ)
  simpa only [integrableOn_univ] using hi

/-- On every bounded radial interval, all unit-direction Hessian values
have one uniform real bound. -/
theorem green_radial_hessian_bounded_on_interval
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (a b : ℝ) :
    ∃ C : ℝ, ∀ r ∈ Set.Icc a b,
      ∀ n : sphere (0 : EuclideanThree) 1,
        ‖(greenSpatialHessian φ (r • n.1) n.1) n.1‖ ≤ C := by
  let h : ℝ × sphere (0 : EuclideanThree) 1 → ℝ :=
    fun p => (greenSpatialHessian φ (p.1 • p.2.1) p.2.1) p.2.1
  have hc : Continuous h := by
    exact (((green_test_hessian_continuous φ).comp
      (by fun_prop : Continuous
        (fun p : ℝ × sphere (0 : EuclideanThree) 1 => p.1 • p.2.1))).clm_apply
        (by fun_prop : Continuous
          (fun p : ℝ × sphere (0 : EuclideanThree) 1 => p.2.1))).clm_apply
        (by fun_prop : Continuous
          (fun p : ℝ × sphere (0 : EuclideanThree) 1 => p.2.1))
  let K : Set (ℝ × sphere (0 : EuclideanThree) 1) :=
    Set.Icc a b ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hbounded : Bornology.IsBounded (h '' K) := (hK.image hc).isBounded
  have hb : ∃ C : ℝ, ∀ y ∈ h '' K, ‖y‖ ≤ C :=
    (isBounded_iff_forall_norm_le (s := h '' K)).mp hbounded
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  intro r hr n
  exact hC (h (r, n)) ⟨(r, n), ⟨hr, Set.mem_univ n⟩, rfl⟩

/-- The first radial-gradient integrand is integrable on the sphere at
each fixed radius. -/
theorem green_radial_gradient_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) :
    Integrable (fun n : sphere (0 : EuclideanThree) 1 =>
      (fderiv ℝ φ (r • n.1)) n.1)
      (volume : Measure EuclideanThree).toSphere := by
  have hcont : Continuous (fderiv ℝ φ) :=
    φ.contDiff.continuous_fderiv (by simp)
  have hc : Continuous (fun n : sphere (0 : EuclideanThree) 1 =>
      (fderiv ℝ φ (r • n.1)) n.1) := by
    exact (hcont.comp (by fun_prop : Continuous
      (fun n : sphere (0 : EuclideanThree) 1 => r • n.1))).clm_apply
        (by fun_prop : Continuous
          (fun n : sphere (0 : EuclideanThree) 1 => n.1))
  have hi := hc.continuousOn.integrableOn_compact
    (μ := (volume : Measure EuclideanThree).toSphere)
    (show IsCompact (Set.univ : Set (sphere (0 : EuclideanThree) 1)) from isCompact_univ)
  simpa only [integrableOn_univ] using hi

/-- The actual second radial derivative candidate: the normalized angular
average of the spatial Hessian in the unit radial direction twice. -/
noncomputable def greenSphericalMeanSecond
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    ∫ n : sphere (0 : EuclideanThree) 1,
      (greenSpatialHessian φ (r • n.1) n.1) n.1
        ∂(volume : Measure EuclideanThree).toSphere

/-- The first radial derivative of the physical spherical mean has the
Hessian average as its actual derivative at every radius. -/
theorem green_spherical_mean_first_hasDerivAt
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤)
    (r : ℝ) :
    HasDerivAt (greenSphericalMeanFirst φ)
      (greenSphericalMeanSecond φ r) r := by
  obtain ⟨C, hC⟩ := green_radial_hessian_bounded_on_interval φ (r - 1) (r + 1)
  have hs : Set.Ioo (r - 1) (r + 1) ∈ nhds r :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF : HasDerivAt
      (fun t : ℝ => ∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ (t • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere)
      (∫ n : sphere (0 : EuclideanThree) 1,
        (greenSpatialHessian φ (r • n.1) n.1) n.1
          ∂(volume : Measure EuclideanThree).toSphere) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (α := sphere (0 : EuclideanThree) 1)
      (μ := (volume : Measure EuclideanThree).toSphere)
      (𝕜 := ℝ) (E := ℝ)
      (F := fun t n => (fderiv ℝ φ (t • n.1)) n.1)
      (F' := fun t n => (greenSpatialHessian φ (t • n.1) n.1) n.1)
      (s := Set.Ioo (r - 1) (r + 1))
      (bound := fun _ => C) hs
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall (fun t =>
        (green_radial_gradient_integrable φ t).aestronglyMeasurable)
    · exact green_radial_gradient_integrable φ r
    · exact (green_radial_hessian_integrable φ r).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun n t ht =>
        hC t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ n)
    · exact integrable_const C
    · exact Filter.Eventually.of_forall (fun n t _ =>
        green_radial_gradient_hasDerivAt φ n t)
  change HasDerivAt
    (fun t : ℝ => (4 * Real.pi)⁻¹ *
      ∫ n : sphere (0 : EuclideanThree) 1,
        (fderiv ℝ φ (t • n.1)) n.1
          ∂(volume : Measure EuclideanThree).toSphere)
    ((4 * Real.pi)⁻¹ *
      ∫ n : sphere (0 : EuclideanThree) 1,
        (greenSpatialHessian φ (r • n.1) n.1) n.1
          ∂(volume : Measure EuclideanThree).toSphere) r
  exact hF.const_mul (4 * Real.pi)⁻¹

/-- The Hessian average is continuous in radius. The proof reuses the
uniform bound on a compact radial interval around each requested point. -/
theorem green_spherical_mean_second_continuous
    (φ : TestFunction (⊤ : TopologicalSpace.Opens EuclideanThree) ℝ ⊤) :
    Continuous (greenSphericalMeanSecond φ) := by
  rw [continuous_iff_continuousAt]
  intro r
  obtain ⟨C, hC⟩ := green_radial_hessian_bounded_on_interval φ (r - 1) (r + 1)
  have hs : Set.Ioo (r - 1) (r + 1) ∈ nhds r :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hmean : Tendsto
      (fun t : ℝ => ∫ n : sphere (0 : EuclideanThree) 1,
        (greenSpatialHessian φ (t • n.1) n.1) n.1
          ∂(volume : Measure EuclideanThree).toSphere)
      (nhds r)
      (nhds (∫ n : sphere (0 : EuclideanThree) 1,
        (greenSpatialHessian φ (r • n.1) n.1) n.1
          ∂(volume : Measure EuclideanThree).toSphere)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Filter.Eventually.of_forall (fun t =>
        (green_radial_hessian_integrable φ t).aestronglyMeasurable)
    · refine ⟨C, ?_⟩
      filter_upwards [hs] with t ht
      exact Filter.Eventually.of_forall (fun n =>
        hC t ⟨le_of_lt ht.1, le_of_lt ht.2⟩ n)
    · exact Filter.Eventually.of_forall (fun n => by
        have hc : Continuous (fun t : ℝ =>
            (greenSpatialHessian φ (t • n.1) n.1) n.1) := by
          exact (((green_test_hessian_continuous φ).comp
            (by fun_prop : Continuous (fun t : ℝ => t • n.1))).clm_apply
              continuous_const).clm_apply continuous_const
        exact (hc.continuousAt (x := r)).tendsto)
  change Tendsto (greenSphericalMeanSecond φ) (nhds r)
    (nhds (greenSphericalMeanSecond φ r))
  exact tendsto_const_nhds.mul hmean


end Continuance.SourcePairFiltering
