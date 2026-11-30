import Continuance.SourcePairFiltering.GreenMatrixClassicalUniqueness
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Continuance.SourcePairFiltering.GreenTestLaplacian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic

/-!
# PUB04: weak-to-classical spatial bridge

Compactly supported smooth spatial tests permit two integrations by parts
against any globally C² scalar field. The exact Euclidean Laplacian is
self-adjoint under that pairing. A continuous residual whose pairing with
all such tests vanishes is pointwise zero.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem directional_integral_by_parts
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) (v : E3) :
    (∫ x : E3, φ x * fderiv ℝ (fun y => fderiv ℝ u y v) x v) =
      ∫ x : E3, u x * fderiv ℝ (fun y => fderiv ℝ (φ : E3 → ℝ) y v) x v := by
  let φ₁ : E3 → ℝ := fun x => fderiv ℝ (φ : E3 → ℝ) x v
  let u₁ : E3 → ℝ := fun x => fderiv ℝ u x v
  have hφ₁ : ContDiff ℝ 1 φ₁ :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hu₁ : ContDiff ℝ 1 u₁ :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hφ₁supp : HasCompactSupport φ₁ := φ.hasCompactSupport.fderiv_apply ℝ v
  have hφ₂supp : HasCompactSupport (fun x : E3 => fderiv ℝ φ₁ x v) :=
    hφ₁supp.fderiv_apply ℝ v
  have hφ₂cont : Continuous (fun x : E3 => fderiv ℝ φ₁ x v) :=
    ((hφ₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hu₂cont : Continuous (fun x : E3 => fderiv ℝ u₁ x v) :=
    ((hu₁.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have ha := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := (φ : E3 → ℝ)) (g := u₁) (v := v) (μ := volume)
      ((hφ₁.continuous.mul hu₁.continuous).integrable_of_hasCompactSupport
        hφ₁supp.mul_right)
      ((φ.continuous.mul hu₂cont).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right)
      ((φ.continuous.mul hu₁.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right)
      (fun x _ => φ.contDiff.differentiable (by simp) x)
      (fun x _ => hu₁.differentiable (by simp) x)
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := u) (g := φ₁) (v := v) (μ := volume)
      ((hu₁.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport
        hφ₁supp.mul_left)
      ((hu.continuous.mul hφ₂cont).integrable_of_hasCompactSupport
        hφ₂supp.mul_left)
      ((hu.continuous.mul hφ₁.continuous).integrable_of_hasCompactSupport
        hφ₁supp.mul_left)
      (fun x _ => hu.differentiable (by simp) x)
      (fun x _ => hφ₁.differentiable (by simp) x)
  change (∫ x : E3, φ x * fderiv ℝ u₁ x v) = _
  change (∫ x : E3, φ x * fderiv ℝ u₁ x v) =
    ∫ x : E3, u x * fderiv ℝ φ₁ x v
  rw [ha, hb]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem laplacian_eq_directional_sum
    (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) (x : E3) :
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

private theorem directional_second_continuous
    (f : E3 → ℝ) (hf : ContDiff ℝ 2 f) (v : E3) :
    Continuous (fun x : E3 => fderiv ℝ (fun y => fderiv ℝ f y v) x v) := by
  have hfirst : ContDiff ℝ 1 (fun x : E3 => fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact ((hfirst.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem laplacian_integral_by_parts
    (φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤)
    (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) :
    (∫ x : E3, φ x * Laplacian.laplacian u x) =
      ∫ x : E3, u x * Laplacian.laplacian (φ : E3 → ℝ) x := by
  let b := stdOrthonormalBasis ℝ E3
  have hφ : ContDiff ℝ 2 (φ : E3 → ℝ) := φ.contDiff.of_le (by simp)
  have hleft (i : Fin (Module.finrank ℝ E3)) :
      Integrable (fun x : E3 => φ x *
        fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b i)) volume :=
    (φ.continuous.mul (directional_second_continuous u hu (b i)))
      |>.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hright (i : Fin (Module.finrank ℝ E3)) :
      Integrable (fun x : E3 => u x *
        fderiv ℝ (fun y => fderiv ℝ (φ : E3 → ℝ) y (b i)) x (b i)) volume := by
    have hs : HasCompactSupport (fun x : E3 =>
        fderiv ℝ (fun y => fderiv ℝ (φ : E3 → ℝ) y (b i)) x (b i)) :=
      (φ.hasCompactSupport.fderiv_apply ℝ (b i)).fderiv_apply ℝ (b i)
    exact (hu.continuous.mul (directional_second_continuous _ hφ (b i)))
      |>.integrable_of_hasCompactSupport hs.mul_left
  calc
    (∫ x : E3, φ x * Laplacian.laplacian u x)
      = ∫ x : E3, ∑ i : Fin (Module.finrank ℝ E3), φ x *
          fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b i) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [laplacian_eq_directional_sum u hu x, Finset.mul_sum]
    _ = ∑ i : Fin (Module.finrank ℝ E3),
          ∫ x : E3, φ x * fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b i) := by
            exact integral_finsetSum Finset.univ (fun i _ => hleft i)
    _ = ∑ i : Fin (Module.finrank ℝ E3),
          ∫ x : E3, u x * fderiv ℝ (fun y => fderiv ℝ (φ : E3 → ℝ) y (b i)) x (b i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact directional_integral_by_parts φ u hu (b i)
    _ = ∫ x : E3, u x * Laplacian.laplacian (φ : E3 → ℝ) x := by
          rw [← integral_finsetSum Finset.univ (fun i _ => hright i)]
          apply integral_congr_ae
          filter_upwards with x
          rw [laplacian_eq_directional_sum _ hφ x, Finset.mul_sum]

/-- A continuous spatial field is pointwise zero when every smooth compactly
supported test has zero pairing with it. -/
theorem weak_zero_continuous_pointwise
    (F : E3 → ℝ) (hF : Continuous F)
    (hweak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      (∫ x : E3, φ x * F x) = 0) :
    ∀ x, F x = 0 := by
  have hae : ∀ᵐ x ∂(volume : Measure E3), F x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hF.locallyIntegrable
    intro g hg hs
    let φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤ :=
      ⟨g, hg, hs, by simp⟩
    simpa only [smul_eq_mul, φ, TestFunction.coe_mk] using hweak φ
  exact fun x => congrFun ((hF.ae_eq_iff_eq volume continuous_zero).mp hae) x

private theorem laplacian_continuous (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) :
    Continuous (fun x => Laplacian.laplacian u x) := by
  have hH : Continuous (iteratedFDeriv ℝ 2 u) :=
    hu.continuous_iteratedFDeriv (by norm_num)
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  fun_prop

/-- A globally C² scalar field satisfying the homogeneous weak equation
satisfies the exact Euclidean PDE at every point. -/
theorem weak_scalar_homogeneous_pointwise
    (u : E3 → ℝ) (hu : ContDiff ℝ 2 u) (a : ℝ)
    (hweak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      (∫ x : E3, u x * (Laplacian.laplacian (φ : E3 → ℝ) x - a * φ x)) = 0) :
    ∀ x, Laplacian.laplacian u x - a * u x = 0 := by
  let F : E3 → ℝ := fun x => Laplacian.laplacian u x - a * u x
  have hF : Continuous F := (laplacian_continuous u hu).sub (continuous_const.mul hu.continuous)
  apply weak_zero_continuous_pointwise F hF
  intro φ
  have hA : Integrable (fun x : E3 => φ x * Laplacian.laplacian u x) volume :=
    (φ.continuous.mul (laplacian_continuous u hu)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hB : Integrable (fun x : E3 => φ x * (a * u x)) volume :=
    (φ.continuous.mul (continuous_const.mul hu.continuous)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hC : Integrable (fun x : E3 => u x * Laplacian.laplacian (φ : E3 → ℝ) x) volume := by
    have htmp : Integrable (fun x : E3 => u x * greenTestLaplacian φ x) volume :=
      (hu.continuous.mul (greenTestLaplacian φ).continuous).integrable_of_hasCompactSupport
        (greenTestLaplacian φ).hasCompactSupport.mul_left
    convert htmp using 1
    ext x
    simp [green_test_laplacian_apply]
  have hD : Integrable (fun x : E3 => u x * (a * φ x)) volume :=
    (hu.continuous.mul (continuous_const.mul φ.continuous)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.mul_left).mul_left
  have hEq : (∫ x : E3, φ x * Laplacian.laplacian u x) =
      ∫ x : E3, u x * Laplacian.laplacian (φ : E3 → ℝ) x :=
    laplacian_integral_by_parts φ u hu
  calc
    (∫ x : E3, φ x * F x)
      = (∫ x : E3, φ x * Laplacian.laplacian u x) -
          (∫ x : E3, φ x * (a * u x)) := by
            rw [← integral_sub hA hB]
            apply integral_congr_ae
            filter_upwards with x
            dsimp [F]
            ring
    _ = (∫ x : E3, u x * Laplacian.laplacian (φ : E3 → ℝ) x) -
          (∫ x : E3, u x * (a * φ x)) := by
            rw [hEq]
            congr 1
            apply integral_congr_ae
            filter_upwards with x
            ring
    _ = ∫ x : E3, u x *
          (Laplacian.laplacian (φ : E3 → ℝ) x - a * φ x) := by
            rw [← integral_sub hC hD]
            apply integral_congr_ae
            filter_upwards with x
            ring
    _ = 0 := hweak φ

/-- The weak Laplacian of a globally C² field equals a continuous field
pointwise when they have the same pairing with all smooth compact tests. -/
theorem weak_laplacian_eq_pointwise
    (u v : E3 → ℝ) (hu : ContDiff ℝ 2 u) (hv : Continuous v)
    (hweak : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      (∫ x : E3, u x * Laplacian.laplacian (φ : E3 → ℝ) x) =
        ∫ x : E3, φ x * v x) :
    ∀ x, Laplacian.laplacian u x = v x := by
  have hΔ : Continuous (fun x => Laplacian.laplacian u x) := by
    have hH : Continuous (iteratedFDeriv ℝ 2 u) :=
      hu.continuous_iteratedFDeriv (by norm_num)
    simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    apply continuous_finsetSum
    intro i _
    fun_prop
  have hzero := weak_zero_continuous_pointwise
    (fun x => Laplacian.laplacian u x - v x) (hΔ.sub hv)
  have hzero' : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens E3) ℝ ⊤,
      (∫ x : E3, φ x * (Laplacian.laplacian u x - v x)) = 0 := by
    intro φ
    have hA : Integrable (fun x : E3 => φ x * Laplacian.laplacian u x) volume :=
      (φ.continuous.mul hΔ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    have hB : Integrable (fun x : E3 => φ x * v x) volume :=
      (φ.continuous.mul hv).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
    calc
      _ = (∫ x : E3, φ x * Laplacian.laplacian u x) -
            (∫ x : E3, φ x * v x) := by
              rw [← integral_sub hA hB]
              apply integral_congr_ae
              filter_upwards with x
              ring
      _ = 0 := by rw [laplacian_integral_by_parts φ u hu, hweak φ]; ring
  intro x
  have hx := hzero hzero' x
  exact sub_eq_zero.mp hx

end Continuance.SourcePairFiltering
