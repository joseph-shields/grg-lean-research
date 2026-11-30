import Continuance.SourcePairFiltering.GreenIntegrableTemperedBridge
import Continuance.SourcePairFiltering.GreenLocalWeakCompetitor

/-!
# PUB04: essentially bounded entries as tempered matrix fields

An entrywise L∞ difference defines a tempered matrix even when its entries
are not globally L¹. The distribution action is identified with the actual
spatial integral against every Schwartz test and, in particular, against the
paper's real compact tests and their Laplacians.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev TD := 𝓢'(E3, ℂ)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ
private abbrev CM := Matrix (Fin 240) (Fin 240) ℂ

/-- A continuous complex field that tends to zero off compact sets is
essentially bounded. The compact core and the small tail provide one global
norm bound. -/
theorem continuous_decay_memLp_top (f : E3 → ℂ)
    (hf : Continuous f)
    (hdecay : Filter.Tendsto f (Filter.cocompact E3) (nhds 0)) :
    MemLp f ⊤ volume := by
  have htail := hdecay.eventually
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))
  obtain ⟨K, hK, hKtail⟩ := Filter.mem_cocompact.mp htail
  obtain ⟨C, hC⟩ := (hK.image hf).isBounded.exists_norm_le
  have hbound : ∀ x : E3, ‖f x‖ ≤ max C 1 := by
    intro x
    by_cases hx : x ∈ K
    · exact (hC (f x) (Set.mem_image_of_mem f hx)).trans (le_max_left C 1)
    · have hb : f x ∈ Metric.ball (0 : ℂ) 1 := hKtail hx
      have hnorm : ‖f x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
      exact hnorm.le.trans (le_max_right C 1)
  exact memLp_top_of_bound hf.aestronglyMeasurable (max C 1)
    (Filter.Eventually.of_forall hbound)

/-- Every entry of a globally continuous matrix difference that tends to
zero at spatial infinity belongs to L∞. This connects the pointwise decay
contract to the tempered bridge below. -/
theorem continuous_decay_matrix_entry_memLp_top
    (D : E3 → RM) (hD : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (i j : Fin 240) :
    MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume := by
  have heval : Continuous (fun M : RM => (M i j : ℂ)) := by fun_prop
  have hentry : Continuous (fun x : E3 => (D x i j : ℂ)) := heval.comp hD
  have hentry_decay : Filter.Tendsto (fun x : E3 => (D x i j : ℂ))
      (Filter.cocompact E3) (nhds 0) := by
    simpa only [Function.comp_def, Matrix.zero_apply, Complex.ofReal_zero] using
      (heval.tendsto (0 : RM)).comp hdecay
  exact continuous_decay_memLp_top _ hentry hentry_decay

/-- A real spatial field with essentially bounded complexification, viewed
as a tempered distribution. -/
def boundedRealTempered (f : E3 → ℝ)
    (hf : MemLp (fun x : E3 => (f x : ℂ)) ⊤ volume) : TD :=
  MeasureTheory.Lp.toTemperedDistribution
    (hf.toLp (fun x : E3 => (f x : ℂ)) : Lp ℂ ⊤ volume)

/-- The distribution acts by the original spatial integral, even though the
field itself need not be integrable on all of space. -/
theorem boundedRealTempered_apply (f : E3 → ℝ)
    (hf : MemLp (fun x : E3 => (f x : ℂ)) ⊤ volume)
    (φ : 𝓢(E3, ℂ)) :
    boundedRealTempered f hf φ =
      ∫ x : E3, φ x * (f x : ℂ) := by
  simp only [boundedRealTempered, MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [smul_eq_mul]

/-- The actual 240-by-240 matrix of distributions associated with entrywise
essentially bounded real fields. -/
def rootBoundedMatrixTempered (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume) :
    Matrix (Fin 240) (Fin 240) TD :=
  fun i j => boundedRealTempered (fun x => D x i j) (hD i j)

/-- Every matrix entry acts by its original spatial integral on a complex
Schwartz test. -/
theorem rootBoundedMatrixTempered_eval (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    temperedMatrixEval (rootBoundedMatrixTempered D hD) φ i j =
      ∫ x : E3, φ x * (D x i j : ℂ) :=
  boundedRealTempered_apply (fun x => D x i j) (hD i j) φ

/-- The same action on the source equation's real smooth compact test. -/
theorem rootBoundedMatrixTempered_eval_real_test (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    temperedMatrixEval (rootBoundedMatrixTempered D hD)
      (complexifySchwartz (realTestToSchwartz ψ)) i j =
      ∫ x : E3, (ψ x : ℂ) * (D x i j : ℂ) := by
  rw [rootBoundedMatrixTempered_eval]
  congr 1

/-- The same action on the Laplacian of that real compact test. -/
theorem rootBoundedMatrixTempered_eval_laplacian_test (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    temperedMatrixEval (rootBoundedMatrixTempered D hD)
      (Δ (complexifySchwartz (realTestToSchwartz ψ))) i j =
      ∫ x : E3, (greenTestLaplacian ψ x : ℂ) * (D x i j : ℂ) := by
  rw [rootBoundedMatrixTempered_eval]
  apply integral_congr_ae
  filter_upwards with x
  rw [complex_real_test_laplacian_apply]

/-- The finite spectral projection of the bounded-entry tempered matrix
acts through the actual projected spatial matrix entry. -/
theorem root_bounded_projected_entry_action
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (l : Fin 5) (i j : Fin 240) (φ : 𝓢(E3, ℂ)) :
    projectedTempered (rootBoundedMatrixTempered D hD) l i j φ =
      ∫ x : E3, φ x * ((rootTableProjector l * D x) i j : ℂ) := by
  have hφD : ∀ k : Fin 240,
      Integrable (fun x : E3 => φ x * (D x k j : ℂ)) volume := by
    intro k
    exact φ.integrable.mul_of_top_left (hD k j)
  change (∑ k : Fin 240,
    (rootComplexProjector l i k) •
      rootBoundedMatrixTempered D hD k j) φ = _
  simp only [sum_apply, smul_apply]
  simp_rw [rootBoundedMatrixTempered, boundedRealTempered_apply]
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

/-- Every finite projected entry of a globally continuous decaying matrix
is itself continuous and tends to zero at spatial infinity. -/
theorem root_projected_entry_continuous_decay
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (l : Fin 5) (i j : Fin 240) :
    Continuous (fun x : E3 => ((rootTableProjector l * D x) i j : ℂ)) ∧
      Filter.Tendsto (fun x : E3 => ((rootTableProjector l * D x) i j : ℂ))
        (Filter.cocompact E3) (nhds 0) := by
  have heval : Continuous (fun M : RM => ((rootTableProjector l * M) i j : ℂ)) := by
    fun_prop
  constructor
  · exact heval.comp hcont
  · simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_apply,
      Complex.ofReal_zero] using (heval.tendsto (0 : RM)).comp hdecay

private theorem schwartz_mul_bounded_entry_integrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (φ : 𝓢(E3, ℂ)) (i j : Fin 240) :
    Integrable (fun x : E3 => φ x * (D x i j : ℂ)) volume :=
  φ.integrable.mul_of_top_left (hD i j)

/-- The actual complex weak matrix operator equals the spatial weak integral
for entrywise L∞ fields, without assuming global L¹. -/
theorem root_bounded_matrix_weak_action_eq_integral
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (mu eta : ℝ)
    (ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (i j : Fin 240) :
    (-(rootComplexKinetic eta *
        temperedMatrixEval (rootBoundedMatrixTempered D hD)
          (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
      (mu : ℂ)^2 • (rootComplexLaplacian *
        temperedMatrixEval (rootBoundedMatrixTempered D hD)
          (complexifySchwartz (realTestToSchwartz ψ)))) i j =
      ∫ x : E3, (pointWeakIntegrand ψ mu eta D i j x : ℂ) := by
  let φ : 𝓢(E3, ℂ) := complexifySchwartz (realTestToSchwartz ψ)
  let F : E3 → CM := weightedComplexMatrix D (Δ φ)
  let G : E3 → CM := weightedComplexMatrix D φ
  have hF : ∀ r s : Fin 240, Integrable (fun x : E3 => F x r s) volume := by
    intro r s
    simpa only [F, weightedComplexMatrix_apply] using
      schwartz_mul_bounded_entry_integrable D hD (Δ φ) r s
  have hG : ∀ r s : Fin 240, Integrable (fun x : E3 => G x r s) volume := by
    intro r s
    simpa only [G, weightedComplexMatrix_apply] using
      schwartz_mul_bounded_entry_integrable D hD φ r s
  have hA : temperedMatrixEval (rootBoundedMatrixTempered D hD) (Δ φ) =
      Matrix.of (fun r s => ∫ x : E3, F x r s) := by
    ext r s
    simpa only [F, weightedComplexMatrix_apply, Matrix.of_apply] using
      rootBoundedMatrixTempered_eval D hD (Δ φ) r s
  have hB : temperedMatrixEval (rootBoundedMatrixTempered D hD) φ =
      Matrix.of (fun r s => ∫ x : E3, G x r s) := by
    ext r s
    simpa only [G, weightedComplexMatrix_apply, Matrix.of_apply] using
      rootBoundedMatrixTempered_eval D hD φ r s
  change (-(rootComplexKinetic eta *
      temperedMatrixEval (rootBoundedMatrixTempered D hD) (Δ φ)) +
    (mu : ℂ)^2 • (rootComplexLaplacian *
      temperedMatrixEval (rootBoundedMatrixTempered D hD) φ)) i j = _
  rw [hA, hB]
  rw [matrix_weak_integral (rootComplexKinetic eta)
    rootComplexLaplacian F G hF hG ((mu : ℂ)^2) i j]
  apply integral_congr_ae
  filter_upwards with x
  exact weighted_weak_integrand_apply D mu eta ψ x i j

private theorem bounded_entry_locallyIntegrable
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (i j : Fin 240) :
    LocallyIntegrable (fun x : E3 => D x i j) volume := by
  have hc : LocallyIntegrable (fun x : E3 => (D x i j : ℂ)) volume :=
    (hD i j).locallyIntegrable (by simp)
  have hr := Complex.reCLM.locallyIntegrableOn_comp (hc.locallyIntegrableOn Set.univ)
  exact locallyIntegrableOn_univ.mp (by simpa [Function.comp_def] using hr)

/-- A locally integrable, entrywise essentially bounded same-source
competitor satisfies the homogeneous tempered matrix weak equation. -/
theorem root_bounded_same_source_weak_matrix_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0) :
    ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      -(rootComplexKinetic eta *
          temperedMatrixEval (rootBoundedMatrixTempered D hD)
            (Δ (complexifySchwartz (realTestToSchwartz ψ)))) +
        (mu : ℂ)^2 • (rootComplexLaplacian *
          temperedMatrixEval (rootBoundedMatrixTempered D hD)
            (complexifySchwartz (realTestToSchwartz ψ))) = 0 := by
  have hzero := root_local_same_source_weak_difference_zero
    D (bounded_entry_locallyIntegrable D hD) mu eta hmu.le heta hsource
  intro ψ
  ext r s
  rw [root_bounded_matrix_weak_action_eq_integral]
  simp only [Matrix.zero_apply]
  calc
    (∫ x : E3, (pointWeakIntegrand ψ mu eta D r s x : ℂ)) =
        (↑(∫ x : E3, pointWeakIntegrand ψ mu eta D r s x) : ℂ) :=
      integral_complex_ofReal
    _ = 0 := by simp [hzero ψ r s]

/-- All four positive graph sectors vanish for an entrywise L∞
same-source difference. The massless sector is a separate decay problem. -/
theorem root_bounded_same_source_positive_projected_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (l : Fin 5) (hl : l ≠ 0) (i j : Fin 240) :
    projectedTempered (rootBoundedMatrixTempered D hD) l i j = 0 :=
  root_positive_projected_tempered_zero mu eta hmu heta
    (rootBoundedMatrixTempered D hD)
    (root_bounded_same_source_weak_matrix_zero
      D hD mu eta hmu heta hsource) l hl i j

/-- The remaining actual zero graph sector is harmonic as a tempered
distribution for the same bounded-entry class. -/
theorem root_bounded_same_source_zero_projected_harmonic
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    Δ (projectedTempered (rootBoundedMatrixTempered D hD) 0 i j) = 0 :=
  root_zero_projected_tempered_harmonic mu eta
    (rootBoundedMatrixTempered D hD)
    (root_bounded_same_source_weak_matrix_zero
      D hD mu eta hmu heta hsource) i j

/-- The massless sector's squared-frequency Fourier multiplier vanishes.
An L∞ Fourier transform need not be continuous, so this equation alone does
not remove a distribution supported at zero frequency. -/
theorem root_bounded_same_source_zero_frequency_square_zero
    (D : E3 → RM)
    (hD : ∀ i j : Fin 240,
      MemLp (fun x : E3 => (D x i j : ℂ)) ⊤ volume)
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    fourierMultiplierCLM ℂ (fun ξ : E3 => Complex.ofReal (‖ξ‖ ^ 2))
      (projectedTempered (rootBoundedMatrixTempered D hD) 0 i j) = 0 :=
  root_zero_projected_frequency_square_zero mu eta
    (rootBoundedMatrixTempered D hD)
    (root_bounded_same_source_weak_matrix_zero
      D hD mu eta hmu heta hsource) i j

/-- For a globally continuous difference decaying at spatial infinity,
every positive actual graph sector vanishes without a C² hypothesis or
global L¹ integrability. The massless sector remains open in this class. -/
theorem root_continuous_decaying_same_source_positive_projected_zero
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (l : Fin 5) (hl : l ≠ 0) (i j : Fin 240) :
    projectedTempered (rootBoundedMatrixTempered D
      (continuous_decay_matrix_entry_memLp_top D hcont hdecay)) l i j = 0 := by
  exact root_bounded_same_source_positive_projected_zero D
    (continuous_decay_matrix_entry_memLp_top D hcont hdecay)
    mu eta hmu heta hsource l hl i j

/-- The only remaining sector for the same globally continuous decaying
weak competitor is harmonic as a tempered distribution. -/
theorem root_continuous_decaying_same_source_zero_projected_harmonic
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) :
    Δ (projectedTempered (rootBoundedMatrixTempered D
      (continuous_decay_matrix_entry_memLp_top D hcont hdecay)) 0 i j) = 0 :=
  root_bounded_same_source_zero_projected_harmonic D
    (continuous_decay_matrix_entry_memLp_top D hcont hdecay)
    mu eta hmu heta hsource i j

/-- The actual continuous decaying zero-projected spatial entry has zero
weak Laplacian on every complex Schwartz test. This is the exact input for a
weak harmonic Liouville theorem; it is not yet that theorem. -/
theorem root_continuous_decaying_zero_projected_weak_harmonic_integral
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) (φ : 𝓢(E3, ℂ)) :
    (∫ x : E3, (Δ φ) x * ((rootTableProjector 0 * D x) i j : ℂ)) = 0 := by
  have hΔ := root_continuous_decaying_same_source_zero_projected_harmonic
    D hcont hdecay mu eta hmu heta hsource i j
  have hvalue := congrArg (fun u : TD => u φ) hΔ
  simp only [laplacian_apply_apply, zero_apply] at hvalue
  rw [root_bounded_projected_entry_action] at hvalue
  exact hvalue

end

end Continuance.SourcePairFiltering
