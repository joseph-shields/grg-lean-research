import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Radial Green function steps for PUB04 Proposition 2.1

This file establishes the away-from-source differential identity, shrinking
sphere flux and decay of each radial sector. The distributional point-source
identity and uniqueness remain separate. `RootGreenBridge.lean` supplies
the concrete spectral-projector assembly.
-/

namespace Continuance.SourcePairFiltering

/-- The radial Yukawa factor before its 4π normalization. -/
noncomputable def yukawaRadial (kappa radius : ℝ) : ℝ :=
  Real.exp (-kappa * radius) / radius

/-- Its first radial derivative, written without derivative notation. -/
noncomputable def yukawaRadialFirst (kappa radius : ℝ) : ℝ :=
  -(Real.exp (-kappa * radius) * (kappa * radius + 1)) / radius ^ 2

/-- Its second radial derivative. -/
noncomputable def yukawaRadialSecond (kappa radius : ℝ) : ℝ :=
  Real.exp (-kappa * radius) *
    (kappa ^ 2 * radius ^ 2 + 2 * kappa * radius + 2) / radius ^ 3

/-- The first derivative formula holds away from the source point. -/
theorem yukawa_radial_hasDerivAt (kappa radius : ℝ)
    (radius_positive : 0 < radius) :
    HasDerivAt (yukawaRadial kappa)
      (yukawaRadialFirst kappa radius) radius := by
  have radius_ne : radius ≠ 0 := ne_of_gt radius_positive
  have linear : HasDerivAt (fun r : ℝ => -kappa * r) (-kappa) radius := by
    simpa only [Function.id_def, mul_one] using
      (hasDerivAt_id radius).const_mul (-kappa)
  have exponential := (Real.hasDerivAt_exp (-kappa * radius)).comp radius linear
  have inverse := (hasDerivAt_id radius).inv radius_ne
  have product := exponential.mul inverse
  simp only [Function.comp_def, Function.id_def,
    Pi.inv_apply] at product
  convert product using 1
  · ext r; simp [yukawaRadial, div_eq_mul_inv]
  · unfold yukawaRadialFirst
    field_simp [radius_ne]
    ring

/-- The second radial derivative formula holds away from the source. -/
theorem yukawa_radial_first_hasDerivAt (kappa radius : ℝ)
    (radius_positive : 0 < radius) :
    HasDerivAt (yukawaRadialFirst kappa)
      (yukawaRadialSecond kappa radius) radius := by
  have radius_ne : radius ≠ 0 := ne_of_gt radius_positive
  have linear : HasDerivAt (fun r : ℝ => -kappa * r) (-kappa) radius := by
    simpa only [Function.id_def, mul_one] using
      (hasDerivAt_id radius).const_mul (-kappa)
  have exponential := (Real.hasDerivAt_exp (-kappa * radius)).comp radius linear
  have affine : HasDerivAt (fun r : ℝ => kappa * r + 1) kappa radius := by
    simpa only [Function.id_def, mul_one] using
      ((hasDerivAt_id radius).const_mul kappa).add_const 1
  have numerator := (exponential.mul affine).neg
  have denominator := (hasDerivAt_id radius).pow 2
  have quotient := numerator.div denominator (pow_ne_zero 2 radius_ne)
  simp only [Function.comp_def, Function.id_def, Pi.mul_apply,
    Pi.neg_apply, Pi.pow_apply] at quotient
  convert quotient using 1
  · ext r; simp [yukawaRadialFirst]
  · unfold yukawaRadialSecond
    field_simp [radius_ne]
    ring

/-- The Yukawa factor solves the three-dimensional radial Helmholtz
equation at every positive radius. -/
theorem yukawa_radial_helmholtz_away_from_source (kappa radius : ℝ)
    (radius_positive : 0 < radius) :
    -(yukawaRadialSecond kappa radius +
        2 / radius * yukawaRadialFirst kappa radius) +
      kappa ^ 2 * yukawaRadial kappa radius = 0 := by
  have radius_ne : radius ≠ 0 := ne_of_gt radius_positive
  unfold yukawaRadialSecond yukawaRadialFirst yukawaRadial
  field_simp [radius_ne]
  ring

/-- The sector mass parameter is chosen so the rescaled Helmholtz
equation matches the graph Laplacian eigenvalue. -/
theorem sector_mass_balance (mu eta eigenvalue kappa : ℝ)
    (kinetic_ne : 1 + eta * eigenvalue ≠ 0)
    (kappa_square : kappa ^ 2 =
      mu ^ 2 * eigenvalue / (1 + eta * eigenvalue)) :
    (1 + eta * eigenvalue) * kappa ^ 2 = mu ^ 2 * eigenvalue := by
  rw [kappa_square]
  field_simp [kinetic_ne]

/-- Each positive-radius spectral sector solves the source's homogeneous
static field equation after the graph Laplacian is diagonalized. -/
theorem sector_radial_field_equation_away_from_source
    (mu eta eigenvalue kappa radius : ℝ)
    (radius_positive : 0 < radius)
    (kinetic_ne : 1 + eta * eigenvalue ≠ 0)
    (kappa_square : kappa ^ 2 =
      mu ^ 2 * eigenvalue / (1 + eta * eigenvalue)) :
    (1 + eta * eigenvalue) *
        (-(yukawaRadialSecond kappa radius +
            2 / radius * yukawaRadialFirst kappa radius)) +
      mu ^ 2 * eigenvalue * yukawaRadial kappa radius = 0 := by
  have homogeneous := yukawa_radial_helmholtz_away_from_source
    kappa radius radius_positive
  have mass := sector_mass_balance mu eta eigenvalue kappa
    kinetic_ne kappa_square
  calc
    (1 + eta * eigenvalue) *
        (-(yukawaRadialSecond kappa radius +
            2 / radius * yukawaRadialFirst kappa radius)) +
      mu ^ 2 * eigenvalue * yukawaRadial kappa radius =
        (1 + eta * eigenvalue) *
          (-(yukawaRadialSecond kappa radius +
              2 / radius * yukawaRadialFirst kappa radius) +
            kappa ^ 2 * yukawaRadial kappa radius) := by rw [← mass]; ring
    _ = 0 := by rw [homogeneous]; ring

/-- The zero graph eigenvalue is the unscreened inverse-radius sector. -/
theorem zero_sector_radial (radius : ℝ) :
    yukawaRadial 0 radius = 1 / radius := by
  simp [yukawaRadial]

/-- The outward small-sphere flux of the unnormalized Yukawa factor. -/
noncomputable def yukawaSphereFlux (kappa radius : ℝ) : ℝ :=
  -(4 * Real.pi * radius ^ 2 * yukawaRadialFirst kappa radius)

/-- At every positive radius the flux has a nonsingular exact form. -/
theorem yukawa_sphere_flux_formula (kappa radius : ℝ)
    (radius_positive : 0 < radius) :
    yukawaSphereFlux kappa radius =
      4 * Real.pi * Real.exp (-kappa * radius) * (kappa * radius + 1) := by
  have radius_ne : radius ≠ 0 := ne_of_gt radius_positive
  unfold yukawaSphereFlux yukawaRadialFirst
  field_simp [radius_ne]

/-- The shrinking-sphere outward flux is exactly `4π`, independently of the mass. -/
theorem yukawa_sphere_flux_tendsto (kappa : ℝ) :
    Filter.Tendsto (yukawaSphereFlux kappa)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (4 * Real.pi)) := by
  have hcont : ContinuousAt
      (fun radius : ℝ =>
        4 * Real.pi * Real.exp (-kappa * radius) * (kappa * radius + 1)) 0 := by
    fun_prop
  have hlimit : Filter.Tendsto
      (fun radius : ℝ =>
        4 * Real.pi * Real.exp (-kappa * radius) * (kappa * radius + 1))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (4 * Real.pi)) := by
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with radius radius_positive
  exact (yukawa_sphere_flux_formula kappa radius radius_positive).symm

/-- Every physical (nonnegative-mass) radial sector decays at spatial infinity. -/
theorem yukawa_radial_tendsto_zero_atTop (kappa : ℝ) (hkappa : 0 ≤ kappa) :
    Filter.Tendsto (yukawaRadial kappa) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hkappa with hzero | hpositive
  · subst kappa
    change Filter.Tendsto (fun radius : ℝ => Real.exp (-(0 : ℝ) * radius) / radius)
      Filter.atTop (nhds 0)
    simpa using
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · have hscaled : Filter.Tendsto (fun radius : ℝ => kappa * radius)
        Filter.atTop Filter.atTop :=
      (Filter.tendsto_id : Filter.Tendsto (id : ℝ → ℝ)
        Filter.atTop Filter.atTop).const_mul_atTop hpositive
    have hexp : Filter.Tendsto (fun radius : ℝ => Real.exp (-(kappa * radius)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled
    have hproduct := hexp.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    change Filter.Tendsto (fun radius : ℝ => Real.exp (-kappa * radius) / radius)
      Filter.atTop (nhds 0)
    simpa [div_eq_mul_inv] using hproduct

end Continuance.SourcePairFiltering
