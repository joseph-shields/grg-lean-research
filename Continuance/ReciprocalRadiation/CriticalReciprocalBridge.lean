import Continuance.ReciprocalRadiation.CriticalBranches

/-!
# PUB07: signed reciprocal exchange of the critical branches

The old and next physical histories use distinct proper-time functions on
opposite sides of a shared conformal coordinate. All scale factors below
are restricted to their respective positive domains.
-/

namespace Continuance.ReciprocalRadiation

/-- The source's `α = H√x_E`. -/
noncomputable def criticalBridgeAlpha (H E : ℝ) : ℝ := H * Real.sqrt E

/-- The signed reciprocal field, smooth through `η=0`. -/
noncomputable def criticalBridgeField (H E η : ℝ) : ℝ :=
  -Real.tanh (criticalBridgeAlpha H E * η) / Real.sqrt E

/-- Old physical scale factor, used only for `η<0`. -/
noncomputable def criticalBridgeOldRadius (H E η : ℝ) : ℝ :=
  1 / criticalBridgeField H E η

/-- Next physical scale factor, used only for `η>0`; the bridge scale is `E`. -/
noncomputable def criticalBridgeNextRadius (H E η : ℝ) : ℝ :=
  -E * criticalBridgeField H E η

/-- Next proper time relative to its bang time. -/
noncomputable def criticalBridgeNextTime (H E η : ℝ) : ℝ :=
  Real.log (Real.cosh (criticalBridgeAlpha H E * η)) / H

/-- Old proper time relative to one origin, defined on `η<0`. -/
noncomputable def criticalBridgeOldTime (H E η : ℝ) : ℝ :=
  -Real.log (-Real.sinh (criticalBridgeAlpha H E * η)) / H

theorem critical_bridge_alpha_pos {H E : ℝ} (hH : 0 < H) (hE : 0 < E) :
    0 < criticalBridgeAlpha H E := by
  unfold criticalBridgeAlpha
  exact mul_pos hH (Real.sqrt_pos.2 hE)

theorem critical_bridge_field_zero (H E : ℝ) :
    criticalBridgeField H E 0 = 0 := by
  simp [criticalBridgeField, criticalBridgeAlpha]

theorem critical_bridge_field_pos_old
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    0 < criticalBridgeField H E η := by
  have hα := critical_bridge_alpha_pos hH hE
  have hu : criticalBridgeAlpha H E * η < 0 := mul_neg_of_pos_of_neg hα hη
  have hsinh : Real.sinh (criticalBridgeAlpha H E * η) < 0 :=
    Real.sinh_neg_iff.mpr hu
  have htanh : Real.tanh (criticalBridgeAlpha H E * η) < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos hsinh (Real.cosh_pos _)
  unfold criticalBridgeField
  exact div_pos (neg_pos.mpr htanh) (Real.sqrt_pos.2 hE)

theorem critical_bridge_old_radius_pos
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    0 < criticalBridgeOldRadius H E η := by
  exact one_div_pos.mpr (critical_bridge_field_pos_old hH hE hη)

theorem critical_bridge_next_radius_explicit
    {H E η : ℝ} (hE : 0 < E) :
    criticalBridgeNextRadius H E η =
      Real.sqrt E * Real.tanh (criticalBridgeAlpha H E * η) := by
  unfold criticalBridgeNextRadius criticalBridgeField
  have hsqrt : (Real.sqrt E)^2 = E := Real.sq_sqrt (le_of_lt hE)
  have hne : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hE)
  field_simp
  rw [hsqrt]
  ring

theorem critical_bridge_next_radius_pos
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : 0 < η) :
    0 < criticalBridgeNextRadius H E η := by
  have hα := critical_bridge_alpha_pos hH hE
  have hu : 0 < criticalBridgeAlpha H E * η := mul_pos hα hη
  have hsinh : 0 < Real.sinh (criticalBridgeAlpha H E * η) :=
    Real.sinh_pos_iff.mpr hu
  have htanh : 0 < Real.tanh (criticalBridgeAlpha H E * η) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsinh (Real.cosh_pos _)
  rw [critical_bridge_next_radius_explicit hE]
  exact mul_pos (Real.sqrt_pos.2 hE) htanh

theorem critical_bridge_next_time_pos
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : 0 < η) :
    0 < criticalBridgeNextTime H E η := by
  have hu : criticalBridgeAlpha H E * η ≠ 0 :=
    ne_of_gt (mul_pos (critical_bridge_alpha_pos hH hE) hη)
  unfold criticalBridgeNextTime
  exact div_pos (Real.log_pos (Real.one_lt_cosh.mpr hu)) hH

theorem critical_bridge_reciprocal_product
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    criticalBridgeOldRadius H E η * criticalBridgeNextRadius H E η = -E := by
  have hs : criticalBridgeField H E η ≠ 0 :=
    ne_of_gt (critical_bridge_field_pos_old hH hE hη)
  unfold criticalBridgeOldRadius criticalBridgeNextRadius
  field_simp

private theorem tanh_sq_eq_one_sub_inv_cosh_sq (u : ℝ) :
    (Real.tanh u)^2 = 1 - 1 / (Real.cosh u)^2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  have hident := Real.cosh_sq_sub_sinh_sq u
  field_simp
  nlinarith

private theorem exp_neg_two_log (c : ℝ) (hc : 0 < c) :
    Real.exp (-(2 * Real.log c)) = 1 / c^2 := by
  rw [show -(2 * Real.log c) = -(Real.log c + Real.log c) by ring,
    Real.exp_neg, Real.exp_add, Real.exp_log hc]
  ring

/-- The signed reciprocal field obeys the critical conformal-time equation,
including at the crossover. -/
theorem critical_bridge_field_hasDerivAt
    {H E : ℝ} (hH : 0 < H) (hE : 0 < E) (η : ℝ) :
    HasDerivAt (criticalBridgeField H E)
      (-H * (1 - E * (criticalBridgeField H E η)^2)) η := by
  let α := criticalBridgeAlpha H E
  let u := α * η
  have hlin : HasDerivAt (fun s : ℝ => α * s) α η := by
    convert (hasDerivAt_id η).const_mul α using 1
    · funext s
      dsimp
    · ring
  have hsin := (Real.hasDerivAt_sinh u).comp η hlin
  have hcosh := (Real.hasDerivAt_cosh u).comp η hlin
  have hquot := hsin.div hcosh (ne_of_gt (Real.cosh_pos u))
  have hfield := hquot.neg.div_const (Real.sqrt E)
  convert hfield using 1
  · funext s
    rw [criticalBridgeField, Real.tanh_eq_sinh_div_cosh]
    rfl
  · have hcosh_ne : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
    have hroot_ne : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hE)
    have hroot_sq : (Real.sqrt E)^2 = E := Real.sq_sqrt (le_of_lt hE)
    have hid := Real.cosh_sq_sub_sinh_sq u
    change -H * (1 - E * (-Real.tanh u / Real.sqrt E)^2) =
      -((Real.cosh u * α * Real.cosh u -
          Real.sinh u * (Real.sinh u * α)) / (Real.cosh u)^2) / Real.sqrt E
    rw [Real.tanh_eq_sinh_div_cosh]
    dsimp [α, criticalBridgeAlpha]
    field_simp [hcosh_ne, hroot_ne]
    nlinarith

theorem critical_bridge_field_derivative_at_crossover
    {H E : ℝ} (hH : 0 < H) (hE : 0 < E) :
    HasDerivAt (criticalBridgeField H E) (-H) 0 := by
  simpa [critical_bridge_field_zero] using
    critical_bridge_field_hasDerivAt hH hE 0

/-- The next-side proper-time differential equals its positive physical
scale factor on the next aeon's conformal domain. -/
theorem critical_bridge_next_time_hasDerivAt
    {H E : ℝ} (hH : 0 < H) (hE : 0 < E) (η : ℝ) :
    HasDerivAt (criticalBridgeNextTime H E)
      (criticalBridgeNextRadius H E η) η := by
  let α := criticalBridgeAlpha H E
  let u := α * η
  have hlin : HasDerivAt (fun s : ℝ => α * s) α η := by
    convert (hasDerivAt_id η).const_mul α using 1
    · funext s
      dsimp
    · ring
  have hcosh := (Real.hasDerivAt_cosh u).comp η hlin
  have hlog := hcosh.log (ne_of_gt (Real.cosh_pos u))
  have htime := hlog.div_const H
  convert htime using 1
  · funext s
    change Real.log (Real.cosh (α * s)) / H =
      Real.log (Real.cosh (α * s)) / H
    rfl
  · change criticalBridgeNextRadius H E η =
      (Real.sinh u * α / Real.cosh u) / H
    rw [critical_bridge_next_radius_explicit hE, Real.tanh_eq_sinh_div_cosh]
    dsimp [u, α, criticalBridgeAlpha]
    field_simp [ne_of_gt hH, ne_of_gt (Real.cosh_pos (H * Real.sqrt E * η))]

/-- Eliminating the next proper time gives exactly the source lower critical
solution's squared radius. -/
theorem critical_bridge_next_is_lower_branch
    {H E : ℝ} (hH : 0 < H) (hE : 0 < E) (η : ℝ) :
    (criticalBridgeNextRadius H E η)^2 =
      E * (1 - Real.exp (-(2 * H * criticalBridgeNextTime H E η))) := by
  let u := criticalBridgeAlpha H E * η
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hlogarg : -(2 * H * criticalBridgeNextTime H E η) =
      -(2 * Real.log (Real.cosh u)) := by
    unfold criticalBridgeNextTime
    dsimp [u]
    field_simp [ne_of_gt hH]
  rw [hlogarg, exp_neg_two_log (Real.cosh u) hc]
  rw [critical_bridge_next_radius_explicit hE]
  have htanh := tanh_sq_eq_one_sub_inv_cosh_sq u
  calc
    (Real.sqrt E * Real.tanh u)^2 = E * (Real.tanh u)^2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hE)]
    _ = E * (1 - 1 / Real.cosh u ^ 2) := by rw [htanh]

theorem critical_bridge_old_radius_explicit
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    criticalBridgeOldRadius H E η =
      -(Real.sqrt E * Real.cosh (criticalBridgeAlpha H E * η) /
        Real.sinh (criticalBridgeAlpha H E * η)) := by
  let u := criticalBridgeAlpha H E * η
  have hu : u < 0 := mul_neg_of_pos_of_neg (critical_bridge_alpha_pos hH hE) hη
  have hsinh : Real.sinh u ≠ 0 :=
    (Real.sinh_ne_zero).mpr (ne_of_lt hu)
  have hcosh : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  have hroot : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hE)
  unfold criticalBridgeOldRadius criticalBridgeField
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The old-side proper-time differential equals its positive physical
scale factor on the old aeon's conformal domain. -/
theorem critical_bridge_old_time_hasDerivAt
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    HasDerivAt (criticalBridgeOldTime H E)
      (criticalBridgeOldRadius H E η) η := by
  let α := criticalBridgeAlpha H E
  let u := α * η
  have hu : u < 0 := mul_neg_of_pos_of_neg (critical_bridge_alpha_pos hH hE) hη
  have hsinh : Real.sinh u < 0 := Real.sinh_neg_iff.mpr hu
  have hlin : HasDerivAt (fun s : ℝ => α * s) α η := by
    convert (hasDerivAt_id η).const_mul α using 1
    · funext s
      dsimp
    · ring
  have hsin := (Real.hasDerivAt_sinh u).comp η hlin
  have hlog := hsin.neg.log (ne_of_gt (neg_pos.mpr hsinh))
  have htime := hlog.neg.div_const H
  convert htime using 1
  · funext s
    change -(Real.log (-Real.sinh (α * s))) / H =
      -(Real.log (-Real.sinh (α * s))) / H
    rfl
  · change criticalBridgeOldRadius H E η =
      -((-(Real.cosh u * α)) / (-Real.sinh u)) / H
    rw [critical_bridge_old_radius_explicit hH hE hη]
    dsimp [u, α, criticalBridgeAlpha]
    field_simp [ne_of_gt hH, ne_of_lt hsinh]

/-- Eliminating the old proper time gives the source upper critical family
with integration coefficient `C=E`. Its arbitrary positive coefficient is a
choice of the old proper-time origin. -/
theorem critical_bridge_old_is_upper_branch
    {H E η : ℝ} (hH : 0 < H) (hE : 0 < E) (hη : η < 0) :
    (criticalBridgeOldRadius H E η)^2 =
      E + E * Real.exp (2 * H * criticalBridgeOldTime H E η) := by
  let u := criticalBridgeAlpha H E * η
  have hu : u < 0 := mul_neg_of_pos_of_neg (critical_bridge_alpha_pos hH hE) hη
  have hsin : Real.sinh u < 0 := Real.sinh_neg_iff.mpr hu
  have hsin_ne : Real.sinh u ≠ 0 := ne_of_lt hsin
  have hneg_sin : 0 < -Real.sinh u := neg_pos.mpr hsin
  have hlogarg : 2 * H * criticalBridgeOldTime H E η =
      -(2 * Real.log (-Real.sinh u)) := by
    unfold criticalBridgeOldTime
    dsimp [u]
    field_simp [ne_of_gt hH]
  have hcosh_sq : (Real.cosh u)^2 = (Real.sinh u)^2 + 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u]
  calc
    (criticalBridgeOldRadius H E η)^2 =
        E * (Real.cosh u)^2 / (Real.sinh u)^2 := by
      rw [critical_bridge_old_radius_explicit hH hE hη]
      rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hE)]
    _ = E + E / (Real.sinh u)^2 := by
      rw [hcosh_sq]
      field_simp [hsin_ne]
    _ = E + E * Real.exp (2 * H * criticalBridgeOldTime H E η) := by
      rw [hlogarg, exp_neg_two_log (-Real.sinh u) hneg_sin]
      ring

/-- The parametrized next branch is exactly the source's bang-time formula. -/
theorem critical_bridge_next_source_lower
    {k Λ : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (tB η : ℝ) :
    (criticalBridgeNextRadius (supercriticalH Λ) (criticalRadiusSq k Λ) η)^2 =
      criticalLowerSquaredRadiusAt k Λ tB
        (tB + criticalBridgeNextTime (supercriticalH Λ) (criticalRadiusSq k Λ) η) := by
  have hE : 0 < criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  rw [critical_bridge_next_is_lower_branch (supercritical_H_pos hΛ) hE]
  unfold criticalLowerSquaredRadiusAt criticalLowerSquaredRadius
  congr 1
  ring

/-- The old conformal domain parametrizes the printed upper family with
`C=E`; changing the old proper-time origin changes this coefficient. -/
theorem critical_bridge_old_source_upper
    {k Λ η : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (hη : η < 0) :
    (criticalBridgeOldRadius (supercriticalH Λ) (criticalRadiusSq k Λ) η)^2 =
      criticalUpperSquaredRadius k Λ (criticalRadiusSq k Λ)
        (criticalBridgeOldTime (supercriticalH Λ) (criticalRadiusSq k Λ) η) := by
  have hE : 0 < criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  rw [critical_bridge_old_is_upper_branch (supercritical_H_pos hΛ) hE hη]
  rfl

end Continuance.ReciprocalRadiation
