import Continuance.SourcePairFiltering.GreenWeakHarmonicConvolutionLaplacian

/-!
# PUB04: weak harmonicity transfers to exact normalized mollifications

The translated normalized bump is already a checked Schwartz test. Two
spatial derivatives of its reflected translate cancel the reflection signs.
Thus the weak Laplacian pairing is exactly the classical Laplacian of the
compact convolution. This file keeps that identification explicit.
-/

namespace Continuance.SourcePairFiltering

noncomputable section

open MeasureTheory
open scoped Laplacian
open scoped Convolution
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private theorem reflectDeriv (f : E3 → ℝ) (hf : Differentiable ℝ f)
    (x z v : E3) :
    fderiv ℝ (fun y : E3 => f (x - y)) z v = -(fderiv ℝ f (x - z) v) := by
  have hsub : DifferentiableAt ℝ (fun y : E3 => x - y) z := by fun_prop
  have hd : fderiv ℝ (fun y : E3 => f (x - y)) z =
      (fderiv ℝ f (x - z)).comp (fderiv ℝ (fun y : E3 => x - y) z) := by
    exact fderiv_fun_comp z (hf (x-z)) hsub
  rw [hd, fderiv_const_sub]
  simp
private theorem reflectSecond (b : E3 → ℝ) (hb : ContDiff ℝ 2 b)
    (x y v : E3) :
    (fderiv ℝ (fun z : E3 => fderiv ℝ (fun q : E3 => b (x - q)) z v) y) v =
      (fderiv ℝ (fun z : E3 => fderiv ℝ b z v) (x - y)) v := by
  have hb_diff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hfirst : (fun z : E3 => fderiv ℝ (fun q : E3 => b (x - q)) z v) =
      (fun z : E3 => -(fderiv ℝ b (x - z) v)) := by
    funext z
    exact reflectDeriv b hb_diff x z v
  rw [hfirst, fderiv_fun_neg]
  have hgv : Differentiable ℝ (fun z : E3 => fderiv ℝ b z v) :=
    ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hr := reflectDeriv (fun z : E3 => fderiv ℝ b z v) hgv x y v
  simp only [neg_apply, hr, neg_neg]
private theorem lapDirReal (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) (x : E3) :
    Laplacian.laplacian f x =
      ∑ i : Fin (Module.finrank ℝ E3),
        fderiv ℝ (fun y => fderiv ℝ f y ((stdOrthonormalBasis ℝ E3) i)) x
          ((stdOrthonormalBasis ℝ E3) i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp
private theorem lapReflect (b : E3 → ℝ) (hb : ContDiff ℝ 2 b)
    (x y : E3) :
    Laplacian.laplacian (fun z : E3 => b (x - z)) y =
      Laplacian.laplacian b (x - y) := by
  have href : ContDiff ℝ 2 (fun z : E3 => b (x - z)) :=
    hb.comp (contDiff_const.sub contDiff_id)
  rw [lapDirReal _ href y, lapDirReal b hb (x-y)]
  apply Finset.sum_congr rfl
  intro i _
  exact reflectSecond b hb x y ((stdOrthonormalBasis ℝ E3) i)
open scoped SchwartzMap
private theorem complexifyLap (φ : 𝓢(E3, ℝ)) (y : E3) :
    (Δ (complexifySchwartz φ)) y = (Laplacian.laplacian (φ : E3 → ℝ) y : ℂ) := by
  rw [SchwartzMap.laplacian_apply]
  change Δ (Complex.ofRealCLM ∘ (φ : E3 → ℝ)) y = _
  rw [(φ.contDiffAt 2).laplacian_CLM_comp_left]
  rfl
/-- The Laplacian of the exact reflected translated Schwartz test is the
translated Laplacian of the normalized bump. -/
theorem greenWeakBump_translated_test_laplacian_apply (n : ℕ) (x y : E3) :
    (Δ (complexifySchwartz (greenWeakBump_translated_test n x))) y =
      (Laplacian.laplacian ((greenWeakBump n).normed volume) (x - y) : ℂ) := by
  rw [complexifyLap]
  have ht : (greenWeakBump_translated_test n x : E3 → ℝ) =
      (fun z : E3 => (greenWeakBump n).normed volume (x - z)) := by
    funext z
    simpa only using greenWeakBump_translated_test_apply n x z
  rw [ht]
  rw [lapReflect _ ((greenWeakBump n).contDiff_normed (n := 2) (μ := volume))]
/-- A continuous field whose pairing with the Laplacian of every translated
normalized bump vanishes has classically harmonic mollifications. -/
theorem greenWeakBump_convolution_harmonic_of_translated_weak (u : E3 → ℂ) (hu : Continuous u)
    (hweak : ∀ n : ℕ, ∀ x : E3,
      (∫ y : E3, (Δ (complexifySchwartz (greenWeakBump_translated_test n x))) y * u y) = 0)
    (n : ℕ) (x : E3) :
    Laplacian.laplacian
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = 0 := by
  rw [greenWeakBump_convolution_laplacian_integral u hu n x]
  simpa only [greenWeakBump_translated_test_laplacian_apply, Complex.real_smul] using hweak n x

/-- Under the actual same-source and continuous-decay contract, every fixed
normalized mollification of a zero-projected matrix entry is classically
harmonic. No spatial derivatives of the original difference are assumed. -/
theorem root_zero_projected_mollifier_harmonic
    (D : E3 → Matrix (Fin 240) (Fin 240) ℝ) (hcont : Continuous D)
    (hdecay : Filter.Tendsto D (Filter.cocompact E3) (nhds 0))
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (hsource : ∀ ψ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      ∀ i j : Fin 240,
      (∫ x : E3, pointWeakIntegrand ψ mu eta
        (fun y => rootGreenMatrix mu eta ‖y‖ + D y) i j x) =
        (1 : Matrix (Fin 240) (Fin 240) ℝ) i j * ψ 0)
    (i j : Fin 240) (n : ℕ) (x : E3) :
    Laplacian.laplacian
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y : E3 => ((rootTableProjector 0 * D y) i j : ℂ))) x = 0 := by
  have hc := (root_projected_entry_continuous_decay D hcont hdecay 0 i j).1
  exact greenWeakBump_convolution_harmonic_of_translated_weak _ hc
    (fun m z => root_zero_projected_translated_bump_weak
      D hcont hdecay mu eta hmu heta hsource i j m z) n x

end

end Continuance.SourcePairFiltering
