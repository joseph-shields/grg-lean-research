import Continuance.SourcePairFiltering.GreenWeakHarmonicMollifier

/-!
# PUB04: classical Laplacian of a normalized compact convolution

This file proves the derivative-under-integral identity needed to compare the
smooth mollification with the checked weak harmonic equation. The final
identification with the reflected translated Schwartz test is separate.
-/

namespace Continuance.SourcePairFiltering

noncomputable section

open MeasureTheory
open scoped Convolution
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private theorem firstDir (K : ℂ →L[ℝ] ℝ →L[ℝ] ℂ) (b : E3 → ℝ) (u : E3 → ℂ)
    (hb : HasCompactSupport b) (hbc : ContDiff ℝ 1 b) (hu : Continuous u)
    (x v : E3) :
    (fderiv ℝ (u ⋆[K, volume] b) x) v =
      ∫ t : E3, K (u t) ((fderiv ℝ b (x - t)) v) := by
  have hd := (hb.hasFDerivAt_convolution_right K (hu.locallyIntegrable (μ := volume)) hbc x).fderiv
  have hv := congrArg (fun A : E3 →L[ℝ] ℂ => A v) hd
  rw [convolution_precompR_apply K (hu.locallyIntegrable (μ := volume))
    (hb.fderiv ℝ) (hbc.continuous_fderiv one_ne_zero) x v] at hv
  simpa only [convolution_def] using hv

private theorem secondDir (K : ℂ →L[ℝ] ℝ →L[ℝ] ℂ) (b : E3 → ℝ) (u : E3 → ℂ)
    (hb : HasCompactSupport b) (hbc : ContDiff ℝ 2 b) (hu : Continuous u)
    (x v w : E3) :
    (fderiv ℝ (fun y : E3 => (fderiv ℝ (u ⋆[K, volume] b) y) v) x) w =
      ∫ t : E3, K (u t)
        ((fderiv ℝ (fun z : E3 => (fderiv ℝ b z) v) (x - t)) w) := by
  let bv : E3 → ℝ := fun z => (fderiv ℝ b z) v
  have hbv : HasCompactSupport bv := hb.fderiv_apply ℝ v
  have hbcv : ContDiff ℝ 1 bv :=
    (hbc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hfirst : (fun y : E3 => (fderiv ℝ (u ⋆[K, volume] b) y) v) =
      (u ⋆[K, volume] bv) := by
    funext y
    simpa only [convolution_def] using firstDir K b u hb (hbc.of_le (by norm_num)) hu y v
  rw [hfirst]
  exact firstDir K bv u hbv hbcv hu x w
open scoped Laplacian
private theorem lapDir (f : E3 → ℂ) (hf : ContDiff ℝ 2 f) (x : E3) :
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

private theorem lapConvolution (K : ℂ →L[ℝ] ℝ →L[ℝ] ℂ) (b : E3 → ℝ) (u : E3 → ℂ)
    (hb : HasCompactSupport b) (hbc : ContDiff ℝ 2 b) (hu : Continuous u) (x : E3) :
    Laplacian.laplacian (u ⋆[K, volume] b) x =
      ∫ t : E3, K (u t) (Laplacian.laplacian b (x - t)) := by
  have hconv : ContDiff ℝ 2 (u ⋆[K, volume] b) := by
    exact (hb.contDiff_convolution_right K hu.locallyIntegrable hbc).of_le (by norm_num)
  let e := stdOrthonormalBasis ℝ E3
  have hint (i : Fin (Module.finrank ℝ E3)) :
      Integrable (fun t : E3 => K (u t)
        ((fderiv ℝ (fun z : E3 => (fderiv ℝ b z) (e i)) (x - t)) (e i))) volume := by
    let bv : E3 → ℝ := fun z => (fderiv ℝ b z) (e i)
    have hsup : HasCompactSupport (fun z : E3 => (fderiv ℝ bv z) (e i)) :=
      (hb.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e i)
    have hcont : Continuous (fun z : E3 => (fderiv ℝ bv z) (e i)) := by
      have hbcv : ContDiff ℝ 1 bv :=
        (hbc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      exact ((hbcv.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    exact (hsup.convolutionExists_right K (hu.locallyIntegrable (μ := volume)) hcont x)
  calc
    Laplacian.laplacian (u ⋆[K, volume] b) x =
      ∑ i : Fin (Module.finrank ℝ E3),
        fderiv ℝ (fun y => fderiv ℝ (u ⋆[K, volume] b) y (e i)) x (e i) :=
      lapDir _ hconv x
    _ = ∑ i : Fin (Module.finrank ℝ E3), ∫ t : E3,
        K (u t) ((fderiv ℝ (fun z : E3 => (fderiv ℝ b z) (e i)) (x - t)) (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact secondDir K b u hb hbc hu x (e i) (e i)
    _ = ∫ t : E3, ∑ i : Fin (Module.finrank ℝ E3),
        K (u t) ((fderiv ℝ (fun z : E3 => (fderiv ℝ b z) (e i)) (x - t)) (e i)) := by
      exact (integral_finsetSum Finset.univ (fun i _ => hint i)).symm
    _ = ∫ t : E3, K (u t) (Laplacian.laplacian b (x - t)) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [lapDirReal b hbc (x - t)]
      exact (map_sum (K (u t)) (fun i : Fin (Module.finrank ℝ E3) =>
        (fderiv ℝ (fun z : E3 => (fderiv ℝ b z) (e i)) (x - t)) (e i)) Finset.univ).symm
/-- The classical Laplacian of a fixed normalized bump convolution is the
spatial integral of the field against the translated Laplacian of that bump.
The proof differentiates twice in each orthonormal direction and exchanges
the finite sum with the integral. -/
theorem greenWeakBump_convolution_laplacian_integral (u : E3 → ℂ) (hu : Continuous u)
    (n : ℕ) (x : E3) :
    Laplacian.laplacian
      ((greenWeakBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      ∫ t : E3, (Laplacian.laplacian ((greenWeakBump n).normed volume) (x - t)) • u t := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have h := lapConvolution L.flip ((greenWeakBump n).normed volume) u
    ((greenWeakBump n).hasCompactSupport_normed (μ := volume))
    ((greenWeakBump n).contDiff_normed (n := 2) (μ := volume)) hu x
  simpa only [L, convolution_flip, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply] using h

end

end Continuance.SourcePairFiltering
