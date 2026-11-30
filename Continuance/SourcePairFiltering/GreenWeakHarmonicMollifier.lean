import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Continuance.SourcePairFiltering.GreenBoundedTemperedBridge

/-!
# PUB04: shrinking mollifiers for the massless weak harmonic sector

The remaining decay-class uniqueness argument can smooth each continuous
projected spatial entry with a normalized compactly supported bump. This
file fixes one explicit shrinking family and checks pointwise recovery.
Showing that the mollifications inherit the weak Laplacian equation is a
separate obligation.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Filter
open scoped Convolution Topology SchwartzMap Laplacian

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev RM := Matrix (Fin 240) (Fin 240) ℝ

/-- A normalized-bump carrier with outer radius tending to zero. -/
def greenWeakBump (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply div_lt_div_of_pos_right
    · norm_num
    · positivity

theorem greenWeakBump_outer_tendsto_zero :
    Tendsto (fun n : ℕ => (greenWeakBump n).rOut) atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  simpa [greenWeakBump, div_eq_mul_inv] using h

/-- Normalized convolution by these explicit bumps recovers each point of
a continuous complex field. -/
theorem greenWeakBump_convolution_tendsto
    (u : E3 → ℂ) (hu : Continuous u) (x : E3) :
    Tendsto (fun n : ℕ =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      atTop (nhds (u x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    greenWeakBump_outer_tendsto_zero hu x

/-- Each fixed normalized bump smooths a continuous field through the two
spatial derivatives needed by the maximum principle. -/
theorem greenWeakBump_convolution_smooth
    (u : E3 → ℂ) (hu : Continuous u) (n : ℕ) :
    ContDiff ℝ 2
      (fun x : E3 =>
        ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) := by
  have hs :=
    ((greenWeakBump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ((greenWeakBump n).contDiff_normed (n := 2) (μ := volume))
    (hu.locallyIntegrable (μ := volume))
  exact hs.of_le (by norm_num)

/-- A fixed compact mollifier preserves decay at spatial infinity. The
integrand is dominated by the bump norm times a global bound for `u`; each
translated value of `u` tends to zero off compact sets. -/
theorem greenWeakBump_convolution_decay
    (u : E3 → ℂ) (hu : Continuous u)
    (hdecay : Tendsto u (cocompact E3) (nhds 0)) (n : ℕ) :
    Tendsto (fun x : E3 =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      (cocompact E3) (nhds 0) := by
  let hc : (cocompact E3).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : E3)]
    infer_instance
  letI := hc
  let b : E3 → ℝ := (greenWeakBump n).normed volume
  have htail := hdecay.eventually
    (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))
  obtain ⟨K, hK, hKtail⟩ := Filter.mem_cocompact.mp htail
  obtain ⟨C₀, hC₀⟩ := (hK.image hu).isBounded.exists_norm_le
  let C : ℝ := max C₀ 1
  have hC : ∀ y : E3, ‖u y‖ ≤ C := by
    intro y
    by_cases hy : y ∈ K
    · exact (hC₀ (u y) (Set.mem_image_of_mem u hy)).trans (le_max_left C₀ 1)
    · have hb : u y ∈ Metric.ball (0 : ℂ) 1 := hKtail hy
      have hn : ‖u y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
      exact hn.le.trans (le_max_right C₀ 1)
  have hbound_int : Integrable (fun t : E3 => C * ‖b t‖) volume :=
    (greenWeakBump n).integrable_normed.norm.const_mul C
  have hmeas : ∀ᶠ x in cocompact E3,
      AEStronglyMeasurable (fun t : E3 => b t • u (x - t)) volume := by
    apply Eventually.of_forall
    intro x
    exact ((greenWeakBump n).contDiff_normed (n := 0) (μ := volume)).continuous
      |>.aestronglyMeasurable.smul
        ((hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hbound : ∀ᶠ x in cocompact E3, ∀ᵐ t ∂volume,
      ‖b t • u (x - t)‖ ≤ C * ‖b t‖ := by
    apply Eventually.of_forall
    intro x
    apply Filter.Eventually.of_forall
    intro t
    calc
      ‖b t • u (x - t)‖ ≤ ‖b t‖ * ‖u (x - t)‖ := norm_smul_le _ _
      _ ≤ ‖b t‖ * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      _ = C * ‖b t‖ := mul_comm _ _
  have hlim : ∀ᵐ t ∂volume,
      Tendsto (fun x : E3 => b t • u (x - t)) (cocompact E3) (nhds (0 : ℂ)) := by
    apply Filter.Eventually.of_forall
    intro t
    have hs : Tendsto (fun x : E3 => x - t) (cocompact E3) (cocompact E3) :=
      (Homeomorph.subRight t).map_cocompact.le
    simpa using (hdecay.comp hs).const_smul (b t)
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := cocompact E3) (f := fun _ : E3 => (0 : ℂ))
    (F := fun x t => b t • u (x - t))
    (fun t : E3 => C * ‖b t‖) hmeas hbound hbound_int hlim
  simpa [b, convolution_def, ContinuousLinearMap.lsmul_apply] using hdct

/-- The translated normalized bump used to test the weak Laplacian at a
chosen spatial point is an actual Schwartz function. -/
def greenWeakBump_translated_test (n : ℕ) (x : E3) : 𝓢(E3, ℝ) := by
  let b : E3 → ℝ := (greenWeakBump n).normed volume
  have hs : HasCompactSupport (fun y : E3 => b (x - y)) := by
    exact (greenWeakBump n).hasCompactSupport_normed (μ := volume) |>.comp_homeomorph
      (Homeomorph.subLeft x)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 => b (x - y)) := by
    exact ((greenWeakBump n).contDiff_normed (n := (⊤ : ℕ∞)) (μ := volume)).comp
      (contDiff_const.sub contDiff_id)
  exact hs.toSchwartzMap hc

theorem greenWeakBump_translated_test_apply (n : ℕ) (x y : E3) :
    greenWeakBump_translated_test n x y = (greenWeakBump n).normed volume (x - y) :=
  rfl

/-- If all normalized mollifications vanish, pointwise recovery forces the
original continuous field to vanish. -/
theorem continuous_zero_of_greenWeakBump_convolution_zero
    (u : E3 → ℂ) (hu : Continuous u)
    (hzero : ∀ n : ℕ, ∀ x : E3,
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = 0) :
    ∀ x : E3, u x = 0 := by
  intro x
  have hz : Tendsto (fun n : ℕ =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      atTop (nhds 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  exact (tendsto_nhds_unique hz (greenWeakBump_convolution_tendsto u hu x)).symm

/-- The mollifiers recover each actual continuous zero-projected spatial
matrix entry pointwise. -/
theorem root_zero_projected_mollifier_recovers
    (D : E3 → RM) (hcont : Continuous D)
    (i j : Fin 240) (x : E3) :
    Tendsto (fun n : ℕ =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : E3 => ((rootTableProjector 0 * D y) i j : ℂ))) x)
      atTop (nhds ((rootTableProjector 0 * D x) i j : ℂ)) := by
  have heval : Continuous (fun M : RM => ((rootTableProjector 0 * M) i j : ℂ)) := by
    fun_prop
  exact greenWeakBump_convolution_tendsto _ (heval.comp hcont) x

/-- Every fixed mollification of the actual zero-projected matrix entry is
twice continuously differentiable, with no derivatives assumed for `D`. -/
theorem root_zero_projected_mollifier_smooth
    (D : E3 → RM) (hcont : Continuous D)
    (i j : Fin 240) (n : ℕ) :
    ContDiff ℝ 2 (fun x : E3 =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : E3 => ((rootTableProjector 0 * D y) i j : ℂ))) x) := by
  have heval : Continuous (fun M : RM => ((rootTableProjector 0 * M) i j : ℂ)) := by
    fun_prop
  exact greenWeakBump_convolution_smooth _ (heval.comp hcont) n

/-- Every fixed mollification of an actual continuous decaying zero-projected
entry also tends to zero at spatial infinity. -/
theorem root_zero_projected_mollifier_decay
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Tendsto D (cocompact E3) (nhds 0))
    (i j : Fin 240) (n : ℕ) :
    Tendsto (fun x : E3 =>
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : E3 => ((rootTableProjector 0 * D y) i j : ℂ))) x)
      (cocompact E3) (nhds 0) := by
  obtain ⟨hc, hd⟩ := root_projected_entry_continuous_decay D hcont hdecay 0 i j
  exact greenWeakBump_convolution_decay _ hc hd n

/-- The checked weak harmonic equation applies to the exact translated
compact bump needed for the convolution's Laplacian. -/
theorem root_zero_projected_translated_bump_weak
    (D : E3 → RM) (hcont : Continuous D)
    (hdecay : Tendsto D (cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : RM) i j * ψ 0)
    (i j : Fin 240) (n : ℕ) (x : E3) :
    (∫ y : E3,
      (Δ (complexifySchwartz (greenWeakBump_translated_test n x))) y *
        ((rootTableProjector 0 * D y) i j : ℂ)) = 0 :=
  root_continuous_decaying_zero_projected_weak_harmonic_integral
    D hcont hdecay mu eta hmu heta hsource i j _

end

end Continuance.SourcePairFiltering
