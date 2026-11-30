import Continuance.SourcePairFiltering.GreenLocalIntegrability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# PUB04: inner radial Green boundary term

The Wronskian term arising from radial integration by parts has the test
function's value at the source as its inner-boundary limit. This is a
one-dimensional boundary calculation; the full distributional identity
still needs integration by parts and the spherical-average bridge.
-/

namespace Continuance.SourcePairFiltering

/-- The radial boundary term for a scalar test profile and its derivative,
before the outer normal orientation is applied. -/
noncomputable def yukawaRadialBoundary
    (kappa : ℝ) (test testFirst : ℝ → ℝ) (radius : ℝ) : ℝ :=
  radius ^ 2 *
    (yukawaRadial kappa radius * testFirst radius -
      yukawaRadialFirst kappa radius * test radius)

/-- Away from zero, all inverse powers cancel in the boundary term. -/
theorem yukawa_radial_boundary_formula
    (kappa radius : ℝ) (test testFirst : ℝ → ℝ)
    (hr : 0 < radius) :
    yukawaRadialBoundary kappa test testFirst radius =
      Real.exp (-kappa * radius) *
        (radius * testFirst radius + (kappa * radius + 1) * test radius) := by
  have hrne : radius ≠ 0 := ne_of_gt hr
  unfold yukawaRadialBoundary yukawaRadial yukawaRadialFirst
  field_simp [hrne]
  ring

/-- If the test profile and its first derivative are continuous at the
source, the inner boundary term tends to the test value there. -/
theorem yukawa_radial_boundary_tendsto_test_at_zero
    (kappa : ℝ) (test testFirst : ℝ → ℝ)
    (htest : ContinuousAt test 0)
    (htestFirst : ContinuousAt testFirst 0) :
    Filter.Tendsto (yukawaRadialBoundary kappa test testFirst)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (test 0)) := by
  have hc : ContinuousAt
      (fun radius : ℝ => Real.exp (-kappa * radius) *
        (radius * testFirst radius + (kappa * radius + 1) * test radius)) 0 := by
    fun_prop
  have hlimit : Filter.Tendsto
      (fun radius : ℝ => Real.exp (-kappa * radius) *
        (radius * testFirst radius + (kappa * radius + 1) * test radius))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (test 0)) := by
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with radius hr
  exact (yukawa_radial_boundary_formula kappa radius test testFirst hr).symm

/-- The Wronskian derivative is the radial weak Helmholtz integrand.
The test's two derivative identities are explicit hypotheses. -/
theorem yukawa_radial_boundary_hasDerivAt
    (kappa radius : ℝ) (test testFirst testSecond : ℝ → ℝ)
    (hr : 0 < radius)
    (htest : HasDerivAt test (testFirst radius) radius)
    (htestFirst : HasDerivAt testFirst (testSecond radius) radius) :
    HasDerivAt (yukawaRadialBoundary kappa test testFirst)
      (-(radius ^ 2 * yukawaRadial kappa radius *
        (-(testSecond radius + 2 / radius * testFirst radius) +
          kappa ^ 2 * test radius))) radius := by
  have hy := yukawa_radial_hasDerivAt kappa radius hr
  have hyFirst := yukawa_radial_first_hasDerivAt kappa radius hr
  have hderiv := ((hasDerivAt_id radius).pow 2).mul
    ((hy.mul htestFirst).sub (hyFirst.mul htest))
  convert hderiv using 1
  · ext r
    rfl
  · have heq := yukawa_radial_helmholtz_away_from_source kappa radius hr
    have hrne : radius ≠ 0 := ne_of_gt hr
    dsimp
    field_simp [hrne] at heq ⊢
    have hm := congrArg (fun z : ℝ => z * test radius) heq
    nlinarith [hm]

/-- The radial weak integrand whose interval integral is a pure boundary
difference. -/
noncomputable def yukawaRadialWeakIntegrand
    (kappa : ℝ) (test testFirst testSecond : ℝ → ℝ) (radius : ℝ) : ℝ :=
  -(radius ^ 2 * yukawaRadial kappa radius *
    (-(testSecond radius + 2 / radius * testFirst radius) +
      kappa ^ 2 * test radius))

/-- On an annulus, radial integration by parts gives exactly the outer
boundary term minus the inner one. -/
theorem yukawa_radial_weak_integral_eq_boundaries
    (kappa a b : ℝ) (test testFirst testSecond : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (htest : ∀ r ∈ Set.Icc a b,
      HasDerivAt test (testFirst r) r)
    (htestFirst : ∀ r ∈ Set.Icc a b,
      HasDerivAt testFirst (testSecond r) r)
    (hint : IntervalIntegrable
      (yukawaRadialWeakIntegrand kappa test testFirst testSecond)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) a b) :
    (∫ r in a..b,
      yukawaRadialWeakIntegrand kappa test testFirst testSecond r) =
      yukawaRadialBoundary kappa test testFirst b -
        yukawaRadialBoundary kappa test testFirst a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    have hr' : r ∈ Set.Icc a b := by
      simpa only [Set.uIcc_of_le hab] using hr
    exact yukawa_radial_boundary_hasDerivAt kappa r test testFirst testSecond
      (lt_of_lt_of_le ha hr'.1) (htest r hr') (htestFirst r hr')
  · exact hint

/-- With a vanishing outer test profile and derivative, the shrinking inner
boundary contributes exactly the test value at the source. This is the
radial one-dimensional weak identity; no arbitrary spatial test is claimed. -/
theorem yukawa_radial_weak_integral_tendsto_test_at_zero
    (kappa b : ℝ) (test testFirst testSecond : ℝ → ℝ)
    (hb : 0 < b)
    (htest0 : ContinuousAt test 0)
    (htestFirst0 : ContinuousAt testFirst 0)
    (houter : test b = 0 ∧ testFirst b = 0)
    (htest : ∀ r, 0 < r → r ≤ b →
      HasDerivAt test (testFirst r) r)
    (htestFirst : ∀ r, 0 < r → r ≤ b →
      HasDerivAt testFirst (testSecond r) r)
    (hint : ∀ a, 0 < a → a ≤ b →
      IntervalIntegrable
        (yukawaRadialWeakIntegrand kappa test testFirst testSecond)
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) a b) :
    Filter.Tendsto
      (fun a : ℝ => -(∫ r in a..b,
        yukawaRadialWeakIntegrand kappa test testFirst testSecond r))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (test 0)) := by
  have hboundary := yukawa_radial_boundary_tendsto_test_at_zero
    kappa test testFirst htest0 htestFirst0
  have houterZero : yukawaRadialBoundary kappa test testFirst b = 0 := by
    rw [yukawa_radial_boundary_formula kappa b test testFirst hb]
    simp [houter.1, houter.2]
  have hiio : Set.Iio b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds hb)
  apply hboundary.congr'
  filter_upwards [self_mem_nhdsWithin, hiio]
    with a ha hab
  have hle : a ≤ b := le_of_lt hab
  have hint' := yukawa_radial_weak_integral_eq_boundaries
    kappa a b test testFirst testSecond ha hle
    (fun r hr => htest r (lt_of_lt_of_le ha hr.1) hr.2)
    (fun r hr => htestFirst r (lt_of_lt_of_le ha hr.1) hr.2)
    (hint a ha hle)
  rw [hint', houterZero]
  ring

end Continuance.SourcePairFiltering
