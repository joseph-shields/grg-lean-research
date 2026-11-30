import Mathlib.Analysis.Distribution.FourierMultiplier
import Continuance.SourcePairFiltering.RootGreenBridge
import Continuance.SourcePairFiltering.GreenSchwartzCutoff
import Continuance.SourcePairFiltering.GreenRealComplexTestBridge

/-!
# PUB04: positive screened Fourier symbols on tempered distributions

A positive constant plus a positive multiple of squared Fourier frequency
annihilates only the zero tempered distribution. This supplies the spectral
uniqueness step for a screened sector after its weak field equation has been
transferred to a tempered distribution and its Fourier multiplier.

The massless zero sector has a symbol vanishing at the origin and is not covered.
-/

namespace Continuance.SourcePairFiltering

open FourierTransform TemperedDistribution
open scoped Laplacian SchwartzMap

noncomputable section

private theorem multiplier_unique
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g h : E → ℂ) (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (hgh : ∀ x, g x * h x = 1)
    (u : 𝓢'(E, F))
    (hu : fourierMultiplierCLM F g u = 0) : u = 0 := by
  have hcomp := fourierMultiplierCLM_fourierMultiplierCLM_apply hg hh u
  rw [hu, map_zero] at hcomp
  have hfun : g * h = (fun _ => 1) := by
    funext x
    exact hgh x
  rw [hfun, fourierMultiplierCLM_const] at hcomp
  simpa using hcomp.symm

/-- A strictly positive screened symbol has no tempered-distribution kernel. -/
theorem positive_screened_fourier_multiplier_unique
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u : 𝓢'(E, F))
    (hu : fourierMultiplierCLM F (fun x : E => Complex.ofReal (a + b * ‖x‖ ^ 2)) u = 0) :
    u = 0 := by
  let s : ℝ := Real.sqrt (b / a)
  let g : E → ℂ := fun x => Complex.ofReal (a + b * ‖x‖ ^ 2)
  let h : E → ℂ := fun x => Complex.ofReal (a⁻¹ * ((1 + ‖s • x‖ ^ 2) ^ (-1 : ℝ)))
  have hg : g.HasTemperateGrowth := by
    dsimp [g]
    fun_prop
  have hh : h.HasTemperateGrowth := by
    dsimp [h]
    have ht : (fun x : E => s • x).HasTemperateGrowth := by fun_prop
    have hp : (fun x : E => (1 + ‖s • x‖ ^ 2) ^ (-1 : ℝ)).HasTemperateGrowth := by
      exact (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp ht
    fun_prop
  have hgh : ∀ x, g x * h x = 1 := by
    intro x
    have hs : s ^ 2 = b / a := by
      dsimp [s]
      exact Real.sq_sqrt (div_nonneg hb.le ha.le)
    have hnorm : ‖s • x‖ ^ 2 = (b / a) * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs]
    have hden : a + b * ‖x‖ ^ 2 = a * (1 + ‖s • x‖ ^ 2) := by
      rw [hnorm]
      field_simp
    have hreal : (a + b * ‖x‖ ^ 2) *
        (a⁻¹ * ((1 + ‖s • x‖ ^ 2) ^ (-1 : ℝ))) = 1 := by
      rw [hden, Real.rpow_neg_one]
      field_simp
    change Complex.ofReal (a + b * ‖x‖ ^ 2) *
      Complex.ofReal (a⁻¹ * ((1 + ‖s • x‖ ^ 2) ^ (-1 : ℝ))) = 1
    exact_mod_cast hreal
  exact multiplier_unique g h hg hh hgh u hu

private theorem fourier_multiplier_add
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g h : E → ℂ) (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth)
    (u : 𝓢'(E,F)) :
    fourierMultiplierCLM F (g+h) u =
      fourierMultiplierCLM F g u + fourierMultiplierCLM F h u := by
  simp [fourierMultiplierCLM_apply, smulLeftCLM_add hg hh]

/-- A tempered distribution solving a screened homogeneous equation vanishes. -/
theorem screened_tempered_pde_unique
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a : ℝ) (ha : 0 < a) (u : 𝓢'(E,F))
    (hu : - Δ u + (a:ℂ) • u = 0) : u = 0 := by
  let b : ℝ := (2 * Real.pi) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hnorm : (fun x : E => Complex.ofReal (‖x‖ ^ 2)).HasTemperateGrowth := by fun_prop
  have hsymbol :
      fourierMultiplierCLM F (fun x : E => Complex.ofReal (a + b * ‖x‖ ^ 2)) u =
      (a : ℂ) • u + (b : ℂ) • fourierMultiplierCLM F (fun x : E => Complex.ofReal (‖x‖ ^ 2)) u := by
    have hfun : (fun x : E => Complex.ofReal (a + b * ‖x‖ ^ 2)) =
        (fun _ : E => (a : ℂ)) + (b : ℂ) • (fun x : E => Complex.ofReal (‖x‖ ^ 2)) := by
      funext x
      simp [Pi.add_apply, Pi.smul_apply]
    rw [hfun, fourier_multiplier_add _ _ (by fun_prop) (by fun_prop)]
    rw [fourierMultiplierCLM_const, fourierMultiplierCLM_smul hnorm]
    simp
  have hlap := laplacian_eq_fourierMultiplierCLM (F := F) u
  apply positive_screened_fourier_multiplier_unique a b ha hb u
  rw [hsymbol]
  rw [hlap] at hu
  simpa only [neg_smul, neg_neg, Complex.coe_smul, add_comm, b] using hu

/-- Positive kinetic and mass coefficients give uniqueness in the tempered class. -/
theorem screened_tempered_pde_coeff_unique
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (u : 𝓢'(E,F))
    (hu : -(c:ℂ) • Δ u + (a:ℂ) • u = 0) : u = 0 := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have h : -Δ u + (a/c : ℂ) • u = 0 := by
    have hu' := congrArg (fun z : 𝓢'(E,F) => (c⁻¹ : ℂ) • z) hu
    have hu'' : -Δ u + ((c:ℂ)⁻¹ * (a:ℂ)) • u = 0 := by
      simpa only [smul_add, smul_neg, smul_smul, mul_neg, inv_mul_cancel₀ hc0,
        one_smul, neg_smul, smul_zero] using hu'
    simpa [div_eq_mul_inv, mul_comm] using hu''
  exact screened_tempered_pde_unique (a/c) (div_pos ha hc) u (by simpa using h)

/-- Each nonzero eigenlevel of the concrete 240-root graph has tempered screened uniqueness. -/
theorem root_screened_tempered_mode_unique
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0)
    (u : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    (hu : -(1 + eta * rootLaplacianEigenvalue l : ℂ) • Δ u +
      (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • u = 0) : u = 0 := by
  have hlevel : 0 < rootLaplacianEigenvalue l := by
    fin_cases l <;> norm_num [rootLaplacianEigenvalue] at *
  exact screened_tempered_pde_coeff_unique _ _ (mul_pos (sq_pos_of_pos hmu) hlevel)
    (root_kinetic_positive eta heta l) u (by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_pow] using hu)

/-- A screened weak equation on all Schwartz tests is the tempered PDE equation. -/
theorem screened_schwartz_weak_unique
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (u : 𝓢'(E,F))
    (hweak : ∀ φ : 𝓢(E, ℂ), - (c:ℂ) • u (Δ φ) + (a:ℂ) • u φ = 0) : u = 0 := by
  apply screened_tempered_pde_coeff_unique a c ha hc u
  ext φ
  simpa [add_apply, laplacian_apply_apply] using hweak φ

/-- The actual positive root sectors are unique under a Schwartz-test weak identity. -/
theorem root_screened_schwartz_weak_unique
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0)
    (u : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    (hweak : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      -(1 + eta * rootLaplacianEigenvalue l : ℂ) • u (Δ φ) +
        (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • u φ = 0) : u = 0 := by
  have hlevel : 0 < rootLaplacianEigenvalue l := by
    fin_cases l <;> norm_num [rootLaplacianEigenvalue] at *
  exact screened_schwartz_weak_unique _ _ (mul_pos (sq_pos_of_pos hmu) hlevel)
    (root_kinetic_positive eta heta l) u (by
      intro φ
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_pow] using hweak φ)

/-- The positive root-sector weak equation needs only compactly supported Schwartz tests. -/
theorem root_screened_compact_schwartz_weak_unique
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0)
    (u : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    (hweak : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      HasCompactSupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      -(1 + eta * rootLaplacianEigenvalue l : ℂ) • u (Δ φ) +
        (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • u φ = 0) :
    u = 0 := by
  apply root_screened_schwartz_weak_unique mu eta hmu heta l hl u
  intro φ
  let v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) → ℂ := fun ψ =>
    -(1 + eta * rootLaplacianEigenvalue l : ℂ) • u (Δ ψ) +
      (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • u ψ
  have hΔ : Continuous (fun ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) => Δ ψ) := by
    simpa only [← SchwartzMap.laplacianCLM_eq'] using
      (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin 3))
        𝓢(EuclideanSpace ℝ (Fin 3), ℂ)).continuous
  have hv : Continuous v := by
    dsimp [v]
    fun_prop (disch := assumption)
  exact continuous_zero_of_compact_schwartz_tests v hv (by
    intro ψ hψ
    exact hweak ψ hψ) φ

/-- The four positive sectors are unique from the real smooth compact test weak equation. -/
theorem root_screened_real_compact_test_weak_unique
    (mu eta : ℝ) (hmu : 0 < mu) (heta : 0 ≤ eta)
    (l : Fin 5) (hl : l ≠ 0)
    (u : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    (hweak : ∀ ψ : TestFunction
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) ℝ ⊤,
      -(1 + eta * rootLaplacianEigenvalue l : ℂ) •
          u (Δ (complexifySchwartz (realTestToSchwartz ψ))) +
        (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) •
          u (complexifySchwartz (realTestToSchwartz ψ)) = 0) :
    u = 0 := by
  let lap := LineDeriv.laplacianCLM ℂ (EuclideanSpace ℝ (Fin 3))
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ)
  let U : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ := u
  let v : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) →L[ℂ] ℂ :=
    -(1 + eta * rootLaplacianEigenvalue l : ℂ) • (U.comp lap) +
      (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • U
  have hv (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
      v φ = -(1 + eta * rootLaplacianEigenvalue l : ℂ) • u (Δ φ) +
        (mu ^ 2 * rootLaplacianEigenvalue l : ℂ) • u φ := by
    simp only [v, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    rw [SchwartzMap.laplacianCLM_eq]
    rfl
  apply root_screened_schwartz_weak_unique mu eta hmu heta l hl u
  intro φ
  rw [← hv]
  apply continuous_linear_zero_of_real_smooth_compact_test v
  intro ψ
  rw [hv]
  exact hweak ψ

end

end Continuance.SourcePairFiltering
