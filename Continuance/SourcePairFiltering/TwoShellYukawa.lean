import Continuance.SourcePairFiltering.AngularYukawa

/-!
# Two exterior spherical shell averages

The nested polar integral models two spherical shells after choosing the
axis between their centres. The exact factorization below is the analytic
core of the two-source convolution. A separate coordinate/measure bridge
is required to identify arbitrary three-dimensional density integrals
with this polar model.
-/

namespace Continuance.SourcePairFiltering

theorem angular_distance_lower_bound
    {R r u : ℝ} (hR : r < R) (hr : 0 ≤ r) (hu : u ≤ 1) :
    R - r ≤ angularDistance R r u := by
  have hRpos : 0 < R := lt_of_le_of_lt hr hR
  have hdiff : 0 ≤ R - r := (sub_pos.mpr hR).le
  have hterm : 0 ≤ 2 * (R * r) * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hRpos.le hr))
      (sub_nonneg.mpr hu)
  have hsq : (R - r) ^ 2 ≤ R ^ 2 + r ^ 2 - 2 * R * r * u := by
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hdiff] at hsqrt
  exact hsqrt

noncomputable def twoShellYukawaAverage
    (kappa R rA rB : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ uB in (-1 : ℝ)..1,
    (1 / 2 : ℝ) * ∫ uA in (-1 : ℝ)..1,
      angularYukawaKernel kappa (angularDistance R rB uB) rA uA

/-- Exact Yukawa factorization for two polar shell averages. -/
theorem two_shell_yukawa_factorization
    {kappa R rA rB : ℝ}
    (hk : 0 ≤ kappa) (hA : 0 ≤ rA) (hB : 0 ≤ rB)
    (hR : rA + rB < R) :
    twoShellYukawaAverage kappa R rA rB =
      Real.exp (-kappa * R) / R *
        sphericalFormKernel kappa rA * sphericalFormKernel kappa rB := by
  have hRB : rB < R := by linarith
  have hRA (u : ℝ) (hu : u ≤ 1) :
      rA < angularDistance R rB u := by
    have h := angular_distance_lower_bound hRB hB hu
    linarith
  have hinner (u : ℝ) (hu : u ≤ 1) :
      (1 / 2 : ℝ) *
        (∫ v in (-1 : ℝ)..1,
          angularYukawaKernel kappa (angularDistance R rB u) rA v) =
      angularYukawaKernel kappa R rB u *
        sphericalFormKernel kappa rA := by
    simpa [angularYukawaKernel] using
      angular_yukawa_integral hk hA (hRA u hu)
  calc
    twoShellYukawaAverage kappa R rA rB =
        (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          angularYukawaKernel kappa R rB u *
            sphericalFormKernel kappa rA := by
              unfold twoShellYukawaAverage
              congr 1
              apply intervalIntegral.integral_congr
              intro u hu
              rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
              exact hinner u hu.2
    _ = ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          angularYukawaKernel kappa R rB u) *
            sphericalFormKernel kappa rA := by
              rw [intervalIntegral.integral_mul_const]
              ring
    _ = Real.exp (-kappa * R) / R *
          sphericalFormKernel kappa rA * sphericalFormKernel kappa rB := by
            rw [angular_yukawa_integral hk hB hRB]
            ring

/-- Nested radial-polar source average. The densities here include their
radial measure weights; no three-dimensional change-of-variables claim is
part of this definition. -/
noncomputable def twoRadialSourceAverage
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (kappa R : ℝ) : ℝ :=
  ∫ b, densityB b *
    (∫ a, densityA a *
      twoShellYukawaAverage kappa R (radiusA a) (radiusB b) ∂μA) ∂μB

theorem two_radial_source_factorization
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : MeasureTheory.Measure α) (μB : MeasureTheory.Measure β)
    (densityA radiusA : α → ℝ) (densityB radiusB : β → ℝ)
    (kappa R supportA supportB : ℝ)
    (hk : 0 ≤ kappa)
    (hrA : ∀ a, 0 ≤ radiusA a) (hrB : ∀ b, 0 ≤ radiusB b)
    (hboundA : ∀ a, densityA a ≠ 0 → radiusA a ≤ supportA)
    (hboundB : ∀ b, densityB b ≠ 0 → radiusB b ≤ supportB)
    (hexterior : supportA + supportB < R) :
    twoRadialSourceAverage μA μB densityA radiusA densityB radiusB
      kappa R =
      Real.exp (-kappa * R) / R *
        spatialFormFactor μA densityA radiusA kappa *
          spatialFormFactor μB densityB radiusB kappa := by
  let base := Real.exp (-kappa * R) / R
  have inner (b : β) (hb : densityB b ≠ 0) :
      (∫ a, densityA a *
        twoShellYukawaAverage kappa R (radiusA a) (radiusB b) ∂μA) =
      spatialFormFactor μA densityA radiusA kappa *
        (base * sphericalFormKernel kappa (radiusB b)) := by
    have hpoint (a : α) :
        densityA a * twoShellYukawaAverage kappa R
          (radiusA a) (radiusB b) =
        (densityA a * sphericalFormKernel kappa (radiusA a)) *
          (base * sphericalFormKernel kappa (radiusB b)) := by
      by_cases ha : densityA a = 0
      · simp [ha]
      have hR : radiusA a + radiusB b < R := by
        have hA := hboundA a ha
        have hB := hboundB b hb
        linarith
      rw [two_shell_yukawa_factorization hk (hrA a) (hrB b) hR]
      dsimp [base]
      ring
    calc
      (∫ a, densityA a *
          twoShellYukawaAverage kappa R (radiusA a) (radiusB b) ∂μA) =
        ∫ a, (densityA a * sphericalFormKernel kappa (radiusA a)) *
          (base * sphericalFormKernel kappa (radiusB b)) ∂μA := by
            congr 1
            funext a
            exact hpoint a
      _ = spatialFormFactor μA densityA radiusA kappa *
          (base * sphericalFormKernel kappa (radiusB b)) := by
            rw [MeasureTheory.integral_mul_const]
            rfl
  have hpointB (b : β) :
      densityB b *
        (∫ a, densityA a *
          twoShellYukawaAverage kappa R (radiusA a) (radiusB b) ∂μA) =
      (densityB b * sphericalFormKernel kappa (radiusB b)) *
        (base * spatialFormFactor μA densityA radiusA kappa) := by
    by_cases hb : densityB b = 0
    · simp [hb]
    rw [inner b hb]
    ring
  unfold twoRadialSourceAverage
  calc
    (∫ b, densityB b *
        (∫ a, densityA a *
          twoShellYukawaAverage kappa R (radiusA a) (radiusB b) ∂μA) ∂μB) =
      ∫ b, (densityB b * sphericalFormKernel kappa (radiusB b)) *
        (base * spatialFormFactor μA densityA radiusA kappa) ∂μB := by
          congr 1
          funext b
          exact hpointB b
    _ = base * spatialFormFactor μA densityA radiusA kappa *
        spatialFormFactor μB densityB radiusB kappa := by
          rw [MeasureTheory.integral_mul_const]
          dsimp [spatialFormFactor]
          ring
    _ = Real.exp (-kappa * R) / R *
        spatialFormFactor μA densityA radiusA kappa *
          spatialFormFactor μB densityB radiusB kappa := rfl

end Continuance.SourcePairFiltering
