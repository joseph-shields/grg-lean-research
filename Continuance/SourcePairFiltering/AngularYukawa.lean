import Continuance.SourcePairFiltering.FiniteSpatialSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Angular Yukawa integral for an exterior observation point

The polar angle is represented by its cosine `u ∈ [-1,1]`. These lemmas
derive the integral from an explicit antiderivative when both the source
radius and inverse range are positive. The endpoint cases are separate.
-/

namespace Continuance.SourcePairFiltering

noncomputable def angularDistance (R r u : ℝ) : ℝ :=
  Real.sqrt (R ^ 2 + r ^ 2 - 2 * R * r * u)

noncomputable def angularYukawaKernel (kappa R r u : ℝ) : ℝ :=
  Real.exp (-kappa * angularDistance R r u) / angularDistance R r u

theorem angular_radicand_positive
    {R r u : ℝ} (hR : r < R) (hr : 0 ≤ r) (hu : u ≤ 1) :
    0 < R ^ 2 + r ^ 2 - 2 * R * r * u := by
  have hRpos : 0 < R := lt_of_le_of_lt hr hR
  have hdiff : 0 < R - r := sub_pos.mpr hR
  have hproduct : 0 ≤ R * r := mul_nonneg hRpos.le hr
  have hterm : 0 ≤ 2 * (R * r) * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) hproduct) (sub_nonneg.mpr hu)
  nlinarith [sq_pos_of_pos hdiff]

theorem angular_distance_positive
    {R r u : ℝ} (hR : r < R) (hr : 0 ≤ r) (hu : u ≤ 1) :
    0 < angularDistance R r u := by
  unfold angularDistance
  exact Real.sqrt_pos.2 (angular_radicand_positive hR hr hu)

theorem angular_distance_hasDerivAt
    {R r u : ℝ} (hR : r < R) (hr : 0 ≤ r) (hu : u ≤ 1) :
    HasDerivAt (angularDistance R r)
      (-R * r / angularDistance R r u) u := by
  have hrad : HasDerivAt
      (fun x : ℝ => R ^ 2 + r ^ 2 - 2 * R * r * x)
      (-2 * R * r) u := by
    convert (hasDerivAt_const u (R ^ 2 + r ^ 2)).sub
      ((hasDerivAt_id u).const_mul (2 * R * r)) using 1
    · funext x
      simp only [Pi.sub_apply, Function.id_def]
    · ring
  have hpos := angular_radicand_positive hR hr hu
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp u hrad
  convert h using 1
  · ext x
    rfl
  · simp only [angularDistance]
    ring

theorem angular_yukawa_primitive_hasDerivAt
    {kappa R r u : ℝ} (hk : 0 < kappa) (hR : r < R)
    (hr : 0 < r) (hu : u ≤ 1) :
    HasDerivAt
      (fun x => Real.exp (-kappa * angularDistance R r x) /
        (kappa * R * r))
      (angularYukawaKernel kappa R r u) u := by
  have hRpos : 0 < R := lt_trans hr hR
  have hd := angular_distance_hasDerivAt hR hr.le hu
  have he := (Real.hasDerivAt_exp (-kappa * angularDistance R r u)).comp u
    (hd.const_mul (-kappa))
  have h := he.div_const (kappa * R * r)
  convert h using 1
  · ext x
    rfl
  · have hdpos := angular_distance_positive hR hr.le hu
    have hknz : kappa ≠ 0 := ne_of_gt hk
    have hRnz : R ≠ 0 := ne_of_gt hRpos
    have hrnz : r ≠ 0 := ne_of_gt hr
    have hdnz : angularDistance R r u ≠ 0 := ne_of_gt hdpos
    simp only [angularYukawaKernel]
    field_simp [hknz, hRnz, hrnz, hdnz]

theorem angular_yukawa_integral_primitive
    {kappa R r : ℝ} (hk : 0 < kappa) (hR : r < R) (hr : 0 < r) :
    (∫ u in (-1 : ℝ)..1, angularYukawaKernel kappa R r u) =
      Real.exp (-kappa * angularDistance R r 1) / (kappa * R * r) -
        Real.exp (-kappa * angularDistance R r (-1)) / (kappa * R * r) := by
  let primitive : ℝ → ℝ := fun x =>
    Real.exp (-kappa * angularDistance R r x) / (kappa * R * r)
  have hcont : ContinuousOn (angularYukawaKernel kappa R r) (Set.Icc (-1 : ℝ) 1) := by
    unfold angularYukawaKernel
    apply ContinuousOn.div
    · unfold angularDistance
      fun_prop
    · unfold angularDistance
      fun_prop
    · intro u hu
      exact ne_of_gt (angular_distance_positive hR hr.le hu.2)
  have hint : IntervalIntegrable (angularYukawaKernel kappa R r)
      MeasureTheory.volume (-1) 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt primitive (angularYukawaKernel kappa R r u) u := by
    intro u hu
    have hu' : u ≤ 1 := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      exact hu.2
    exact angular_yukawa_primitive_hasDerivAt hk hR hr hu'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

theorem angular_distance_one
    {R r : ℝ} (hR : r < R) (_hr : 0 ≤ r) :
    angularDistance R r 1 = R - r := by
  have hpos : 0 ≤ R - r := (sub_pos.mpr hR).le
  calc
    angularDistance R r 1 = Real.sqrt ((R - r) ^ 2) := by
      unfold angularDistance
      congr 1
      ring
    _ = R - r := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]

theorem angular_distance_neg_one
    {R r : ℝ} (hR : r < R) (hr : 0 ≤ r) :
    angularDistance R r (-1) = R + r := by
  have hRpos : 0 < R := lt_of_le_of_lt hr hR
  have hpos : 0 ≤ R + r := add_nonneg hRpos.le hr
  calc
    angularDistance R r (-1) = Real.sqrt ((R + r) ^ 2) := by
      unfold angularDistance
      congr 1
      ring
    _ = R + r := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hpos]

/-- The displayed polar-angle identity for positive radius and inverse range. -/
theorem angular_yukawa_integral_positive
    {kappa R r : ℝ} (hk : 0 < kappa) (hR : r < R) (hr : 0 < r) :
    (1 / 2 : ℝ) *
      (∫ u in (-1 : ℝ)..1, angularYukawaKernel kappa R r u) =
      Real.exp (-kappa * R) / R * sphericalFormKernel kappa r := by
  have hRpos : 0 < R := lt_trans hr hR
  have hkrr : kappa * r ≠ 0 := ne_of_gt (mul_pos hk hr)
  have hkne : kappa ≠ 0 := ne_of_gt hk
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hrne : r ≠ 0 := ne_of_gt hr
  rw [angular_yukawa_integral_primitive hk hR hr,
    angular_distance_one hR hr.le,
    angular_distance_neg_one hR hr.le]
  have hminus : Real.exp (-kappa * (R - r)) =
      Real.exp (-kappa * R) * Real.exp (kappa * r) := by
    rw [show -kappa * (R - r) = -kappa * R + kappa * r by ring,
      Real.exp_add]
  have hplus : Real.exp (-kappa * (R + r)) =
      Real.exp (-kappa * R) * Real.exp (- (kappa * r)) := by
    rw [show -kappa * (R + r) = -kappa * R + -(kappa * r) by ring,
      Real.exp_add]
  rw [hminus, hplus]
  simp only [sphericalFormKernel, hkrr, ↓reduceIte, Real.sinh_eq]
  field_simp [hkne, hRne, hrne]

theorem angular_zero_mass_primitive_hasDerivAt
    {R r u : ℝ} (hR : r < R) (hr : 0 < r) (hu : u ≤ 1) :
    HasDerivAt
      (fun x => -angularDistance R r x / (R * r))
      (angularYukawaKernel 0 R r u) u := by
  have hRpos : 0 < R := lt_trans hr hR
  have hd := angular_distance_hasDerivAt hR hr.le hu
  have h := hd.neg.div_const (R * r)
  convert h using 1
  have hdnz : angularDistance R r u ≠ 0 :=
    ne_of_gt (angular_distance_positive hR hr.le hu)
  have hRnz : R ≠ 0 := ne_of_gt hRpos
  have hrnz : r ≠ 0 := ne_of_gt hr
  simp only [angularYukawaKernel, zero_mul, neg_zero, Real.exp_zero]
  field_simp [hdnz, hRnz, hrnz]

theorem angular_yukawa_integral_zero_mass
    {R r : ℝ} (hR : r < R) (hr : 0 < r) :
    (1 / 2 : ℝ) *
      (∫ u in (-1 : ℝ)..1, angularYukawaKernel 0 R r u) =
      1 / R := by
  have hRpos : 0 < R := lt_trans hr hR
  have hcont : ContinuousOn (angularYukawaKernel 0 R r) (Set.Icc (-1 : ℝ) 1) := by
    unfold angularYukawaKernel
    apply ContinuousOn.div
    · unfold angularDistance
      fun_prop
    · unfold angularDistance
      fun_prop
    · intro u hu
      exact ne_of_gt (angular_distance_positive hR hr.le hu.2)
  have hint : IntervalIntegrable (angularYukawaKernel 0 R r)
      MeasureTheory.volume (-1) 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => -angularDistance R r x / (R * r))
        (angularYukawaKernel 0 R r u) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact angular_zero_mass_primitive_hasDerivAt hR hr hu.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [angular_distance_one hR hr.le,
    angular_distance_neg_one hR hr.le] at h
  rw [h]
  have hRnz : R ≠ 0 := ne_of_gt hRpos
  have hrnz : r ≠ 0 := ne_of_gt hr
  field_simp [hRnz, hrnz]
  ring

theorem angular_distance_zero_radius
    {R u : ℝ} (hR : 0 < R) : angularDistance R 0 u = R := by
  simp [angularDistance, Real.sqrt_sq_eq_abs, abs_of_pos hR]

theorem angular_yukawa_integral_zero_radius
    {kappa R : ℝ} (hR : 0 < R) :
    (1 / 2 : ℝ) *
      (∫ u in (-1 : ℝ)..1, angularYukawaKernel kappa R 0 u) =
      Real.exp (-kappa * R) / R := by
  have hfun : (fun u => angularYukawaKernel kappa R 0 u) =
      fun _ => Real.exp (-kappa * R) / R := by
    funext u
    simp [angularYukawaKernel, angular_distance_zero_radius hR]
  rw [hfun]
  simp
  ring

/-- The manuscript's angular Yukawa identity, including zero cases. -/
theorem angular_yukawa_integral
    {kappa R r : ℝ} (hk : 0 ≤ kappa) (hr : 0 ≤ r) (hR : r < R) :
    (1 / 2 : ℝ) *
      (∫ u in (-1 : ℝ)..1, angularYukawaKernel kappa R r u) =
      Real.exp (-kappa * R) / R * sphericalFormKernel kappa r := by
  by_cases hrzero : r = 0
  · subst r
    simpa [sphericalFormKernel] using
      angular_yukawa_integral_zero_radius (lt_of_le_of_lt hr hR)
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hrzero)
  by_cases hkzero : kappa = 0
  · subst kappa
    simpa [spherical_form_kernel_zero] using
      angular_yukawa_integral_zero_mass hR hrpos
  exact angular_yukawa_integral_positive
    (lt_of_le_of_ne hk (Ne.symm hkzero)) hR hrpos

end Continuance.SourcePairFiltering
