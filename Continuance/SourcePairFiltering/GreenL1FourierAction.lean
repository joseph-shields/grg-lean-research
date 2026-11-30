import Continuance.SourcePairFiltering.GreenIntegrableTemperedBridge
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# PUB04: Fourier action of an integrable spatial entry

The distributional Fourier transform of an L¹ entry acts on Schwartz tests
by integration against the classical, bounded continuous Fourier transform.
This supplies the action identification needed for the massless sector's
remaining Liouville argument.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap RealInnerProductSpace

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ

theorem l1_fourier_tempered_action
    (f : Lp ℂ 1 (volume : Measure E3)) (φ : 𝓢(E3, ℂ)) :
    (𝓕 (Lp.toTemperedDistribution f : 𝓢'(E3, ℂ))) φ =
      ∫ ξ : E3, Real.Lp.fourierTransform f ξ * φ ξ := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have hf : Integrable (f : E3 → ℂ) volume := L1.integrable_coeFn f
  have hφ : Integrable (φ : E3 → ℂ) volume := φ.integrable
  have hswap := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := innerₗ E3)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    continuous_inner hf hφ
  calc
    (∫ x : E3, (𝓕 φ) x * (f x : ℂ)) =
        ∫ x : E3, (f x : ℂ) * (𝓕 (φ : E3 → ℂ)) x := by
          apply integral_congr_ae
          filter_upwards with x
          rw [← SchwartzMap.fourier_coe]
          ring
    _ = ∫ ξ : E3, (𝓕 (f : E3 → ℂ)) ξ * φ ξ := by
      simpa [VectorFourier.fourierIntegral, Real.fourier_eq,
        real_inner_comm, smul_eq_mul] using hswap.symm
    _ = ∫ ξ : E3, Real.Lp.fourierTransform f ξ * φ ξ := by
      rfl

/-- The real-entry constructor used by the PUB04 matrix has this exact
classical Fourier action, without assuming any smoothness of the entry. -/
theorem integrableRealTempered_fourier_action
    (f : E3 → ℝ)
    (hfc : Integrable (fun x : E3 => (f x : ℂ)) volume)
    (φ : 𝓢(E3, ℂ)) :
    (𝓕 (integrableRealTempered f hfc)) φ =
      ∫ ξ : E3, (𝓕 (fun x : E3 => (f x : ℂ))) ξ * φ ξ := by
  rw [integrableRealTempered, l1_fourier_tempered_action]
  have hLp : MemLp (fun x : E3 => (f x : ℂ)) 1 volume :=
    memLp_one_iff_integrable.mpr hfc
  have hFourier := Real.fourierTransform_toLp hLp
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← congrFun hFourier ξ]
  rfl

/-- Apply the Fourier-action identity to every entry of the actual competitor
matrix used in the PUB04 spectral proof. -/
theorem root_l1_matrix_entry_fourier_action
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    (𝓕 (rootIntegrableMatrixTempered D hD i j)) φ =
      ∫ ξ : E3, (𝓕 (fun x : E3 => (D x i j : ℂ))) ξ * φ ξ :=
  integrableRealTempered_fourier_action (fun x => D x i j) (hD i j) φ

/-- Every entry of the actual finite spectral projection of a globally
integrable matrix is integrable, including the massless zero projection. -/
theorem root_projected_entry_integrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (l : Fin 5) (i j : Fin 240) :
    Integrable (fun x : E3 => ((rootTableProjector l * D x) i j : ℂ)) volume := by
  have hsum : Integrable
      (fun x : E3 => ∑ k : Fin 240,
        (rootTableProjector l i k : ℂ) * (D x k j : ℂ)) volume :=
    integrable_finsetSum Finset.univ
      (fun k _ => (hD k j).const_mul (rootTableProjector l i k : ℂ))
  convert hsum using 1
  ext x
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- The spectral projection of the entrywise tempered matrix is precisely the
tempered distribution of the projected integrable spatial entry. -/
theorem root_projected_entry_tempered_eq
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (l : Fin 5) (i j : Fin 240) :
    projectedTempered (rootIntegrableMatrixTempered D hD) l i j =
      integrableRealTempered (fun x => (rootTableProjector l * D x) i j)
        (root_projected_entry_integrable D hD l i j) := by
  ext φ
  have hφD : ∀ k : Fin 240,
      Integrable (fun x : E3 => φ x * (D x k j : ℂ)) volume := by
    intro k
    have hb : ∀ᵐ x : E3 ∂volume,
        ‖φ x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) φ :=
      Filter.Eventually.of_forall (fun x => SchwartzMap.norm_le_seminorm ℝ φ x)
    convert (hD k j).bdd_smul ((SchwartzMap.seminorm ℝ 0 0) φ)
      φ.continuous.aestronglyMeasurable hb using 1
  rw [integrableRealTempered_apply]
  change (∑ k : Fin 240,
    (rootComplexProjector l i k) •
      rootIntegrableMatrixTempered D hD k j) φ = _
  simp only [sum_apply, smul_apply]
  simp_rw [rootIntegrableMatrixTempered, integrableRealTempered_apply]
  simp only [rootComplexProjector, Matrix.map_apply, smul_eq_mul]
  calc
    (∑ k : Fin 240, (rootTableProjector l i k : ℂ) *
      ∫ x : E3, φ x * (D x k j : ℂ)) =
        ∫ x : E3, ∑ k : Fin 240,
          (rootTableProjector l i k : ℂ) * (φ x * (D x k j : ℂ)) := by
            simp_rw [← integral_const_mul]
            rw [integral_finsetSum]
            intro k _
            exact (hφD k).const_mul _
    _ = ∫ x : E3, φ x * ((rootTableProjector l * D x) i j : ℂ) := by
          apply integral_congr_ae
          filter_upwards with x
          simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring

/-- The actual projected sector has the classical Fourier action of its
finite projected L¹ spatial field. This includes the massless zero sector. -/
theorem root_projected_entry_fourier_action
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240, Integrable (fun x : E3 => (D x i j : ℂ)) volume)
    (l : Fin 5) (i j : Fin 240) (φ : 𝓢(E3, ℂ)) :
    (𝓕 (projectedTempered (rootIntegrableMatrixTempered D hD) l i j)) φ =
      ∫ ξ : E3,
        (𝓕 (fun x : E3 => ((rootTableProjector l * D x) i j : ℂ))) ξ * φ ξ := by
  rw [root_projected_entry_tempered_eq]
  exact integrableRealTempered_fourier_action
    (fun x => (rootTableProjector l * D x) i j)
    (root_projected_entry_integrable D hD l i j) φ

end

end Continuance.SourcePairFiltering
