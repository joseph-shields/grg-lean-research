import Continuance.OrbitalQuadrupole.NuisanceLeastSquares

/-!
# PUB06 Theorem 7.2: calibration and inverse error bounds

The inverse estimates are proved for a full-column-rank design with a declared
smallest-gain lower bound. The orbital direction-and-gain block estimate is a
separate source-binding obligation.
-/

namespace Continuance.OrbitalQuadrupole

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A full-rank least-squares fit cannot have larger norm than its input. -/
theorem profile_fitted_norm_le
    (D : X →ₗ[ℝ] Y) (hD : Function.Injective D) (z : Y) :
    ‖D (profilePseudoInverse D hD z)‖ ≤ ‖z‖ := by
  let x := profilePseudoInverse D hD z
  have horth : inner ℝ (z - D x) (D x) = 0 :=
    profile_pseudoinverse_residual_orthogonal D hD z x
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hsum : (z - D x) + D x = z := sub_add_cancel z (D x)
  rw [hsum] at hpyth
  nlinarith [sq_nonneg (‖z - D x‖), norm_nonneg (D x), norm_nonneg z]

/-- The actual nominal least-squares estimate obeys the source's error
numerator, expressed without division by the positive smallest gain. -/
theorem nominal_calibration_error_bound
    (D E : X →ₗ[ℝ] Y) (hD : Function.Injective D)
    (s : ℝ) (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖)
    (q : X) (e : Y) :
    s * ‖profilePseudoInverse D hD ((D + E) q + e) - q‖ ≤
      ‖e‖ + ‖E.toContinuousLinearMap‖ * ‖q‖ := by
  have herr : profilePseudoInverse D hD ((D + E) q + e) - q =
      profilePseudoInverse D hD (E q + e) := by
    simp only [LinearMap.add_apply, map_add]
    rw [profile_pseudoinverse_left_inverse D hD q]
    abel
  rw [herr]
  calc
    s * ‖profilePseudoInverse D hD (E q + e)‖ ≤
        ‖D (profilePseudoInverse D hD (E q + e))‖ := hgain _
    _ ≤ ‖E q + e‖ := profile_fitted_norm_le D hD _
    _ ≤ ‖E q‖ + ‖e‖ := norm_add_le _ _
    _ ≤ ‖e‖ + ‖E.toContinuousLinearMap‖ * ‖q‖ := by
      have h := E.toContinuousLinearMap.le_opNorm q
      change ‖E q‖ ≤ ‖E.toContinuousLinearMap‖ * ‖q‖ at h
      linarith

omit [FiniteDimensional ℝ Y] in
/-- A perturbation reduces the smallest guaranteed gain by at most its
operator norm. This is the source's rank-stability inequality. -/
theorem calibrated_design_lower_gain
    (D E : X →ₗ[ℝ] Y) (s : ℝ)
    (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖) (x : X) :
    (s - ‖E.toContinuousLinearMap‖) * ‖x‖ ≤ ‖(D + E) x‖ := by
  have hE := E.toContinuousLinearMap.le_opNorm x
  change ‖E x‖ ≤ ‖E.toContinuousLinearMap‖ * ‖x‖ at hE
  have htri : ‖D x‖ ≤ ‖(D + E) x‖ + ‖E x‖ := by
    calc
      ‖D x‖ = ‖(D + E) x - E x‖ := by simp
      _ ≤ ‖(D + E) x‖ + ‖E x‖ := norm_sub_le _ _
  have hD := hgain x
  nlinarith

omit [FiniteDimensional ℝ Y] in
/-- A calibrated design stays full rank if its perturbation is smaller than
the nominal smallest gain. -/
theorem calibrated_design_injective
    (D E : X →ₗ[ℝ] Y) (s : ℝ)
    (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖)
    (hsmall : ‖E.toContinuousLinearMap‖ < s) :
    Function.Injective (D + E) := by
  intro x y hxy
  have hzero : (D + E) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hbound := calibrated_design_lower_gain D E s hgain (x - y)
  rw [hzero, norm_zero] at hbound
  have hnorm : ‖x - y‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hsmall) hp]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The source's calibrated inverse has the noise-only numerator and the
reduced smallest-gain denominator, again expressed without division. -/
theorem calibrated_noise_error_bound
    (D E : X →ₗ[ℝ] Y) (s : ℝ)
    (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖)
    (hsmall : ‖E.toContinuousLinearMap‖ < s)
    (q : X) (e : Y) :
    (s - ‖E.toContinuousLinearMap‖) *
      ‖profilePseudoInverse (D + E)
        (calibrated_design_injective D E s hgain hsmall)
        ((D + E) q + e) - q‖ ≤ ‖e‖ := by
  have hbound := nominal_calibration_error_bound
    (D + E) (0 : X →ₗ[ℝ] Y)
    (calibrated_design_injective D E s hgain hsmall)
    (s - ‖E.toContinuousLinearMap‖)
    (calibrated_design_lower_gain D E s hgain) q e
  simpa using hbound

/-- The printed nominal inverse bound with its positive denominator. -/
theorem nominal_calibration_error_div_bound
    (D E : X →ₗ[ℝ] Y) (hD : Function.Injective D)
    (s : ℝ) (hs : 0 < s)
    (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖)
    (q : X) (e : Y) :
    ‖profilePseudoInverse D hD ((D + E) q + e) - q‖ ≤
      (‖e‖ + ‖E.toContinuousLinearMap‖ * ‖q‖) / s := by
  apply (le_div_iff₀ hs).2
  nlinarith [nominal_calibration_error_bound D E hD s hgain q e]

/-- The printed noise-only inverse bound for the perturbed full-rank design. -/
theorem calibrated_noise_error_div_bound
    (D E : X →ₗ[ℝ] Y) (s : ℝ)
    (hgain : ∀ x, s * ‖x‖ ≤ ‖D x‖)
    (hsmall : ‖E.toContinuousLinearMap‖ < s)
    (q : X) (e : Y) :
    ‖profilePseudoInverse (D + E)
      (calibrated_design_injective D E s hgain hsmall)
      ((D + E) q + e) - q‖ ≤
      ‖e‖ / (s - ‖E.toContinuousLinearMap‖) := by
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).2
  nlinarith [calibrated_noise_error_bound D E s hgain hsmall q e]

/-- For an injective finite-dimensional design, the reciprocal norm of its
actual Moore–Penrose inverse is a concrete smallest-gain candidate. -/
noncomputable def profileSmallestGain
    (D : X →ₗ[ℝ] Y) (hD : Function.Injective D) : ℝ :=
  ‖(profilePseudoInverse D hD).toContinuousLinearMap‖⁻¹

theorem profile_pseudoinverse_norm_pos
    [Nontrivial X] (D : X →ₗ[ℝ] Y) (hD : Function.Injective D) :
    0 < ‖(profilePseudoInverse D hD).toContinuousLinearMap‖ := by
  apply norm_pos_iff.mpr
  intro hz
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hzero := congrArg
    (fun T : Y →L[ℝ] X => T (D x)) hz
  change profilePseudoInverse D hD (D x) = 0 at hzero
  rw [profile_pseudoinverse_left_inverse D hD x] at hzero
  exact hx hzero

/-- The concrete reciprocal-pseudoinverse value is positive and bounds the
norm of every design image from below. -/
theorem profile_smallest_gain_contract
    [Nontrivial X] (D : X →ₗ[ℝ] Y) (hD : Function.Injective D) :
    0 < profileSmallestGain D hD ∧
    ∀ x : X, profileSmallestGain D hD * ‖x‖ ≤ ‖D x‖ := by
  let P := (profilePseudoInverse D hD).toContinuousLinearMap
  have hP : 0 < ‖P‖ := profile_pseudoinverse_norm_pos D hD
  constructor
  · exact inv_pos.mpr hP
  · intro x
    have h := P.le_opNorm (D x)
    change ‖profilePseudoInverse D hD (D x)‖ ≤ ‖P‖ * ‖D x‖ at h
    rw [profile_pseudoinverse_left_inverse D hD x] at h
    change ‖P‖⁻¹ * ‖x‖ ≤ ‖D x‖
    calc
      ‖P‖⁻¹ * ‖x‖ ≤ ‖P‖⁻¹ * (‖P‖ * ‖D x‖) :=
        mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr hP))
      _ = ‖D x‖ := by field_simp

/-- No larger positive constant can be a uniform lower gain. Thus the
reciprocal pseudoinverse norm is exactly the smallest singular gain in its
variational characterization. -/
theorem profile_smallest_gain_maximal
    [Nontrivial X] (D : X →ₗ[ℝ] Y) (hD : Function.Injective D)
    (s : ℝ) (hs : 0 < s)
    (hgain : ∀ x : X, s * ‖x‖ ≤ ‖D x‖) :
    s ≤ profileSmallestGain D hD := by
  let P : Y →L[ℝ] X :=
    (profilePseudoInverse D hD).toContinuousLinearMap
  have hP : 0 < ‖P‖ := profile_pseudoinverse_norm_pos D hD
  have hPinv : ‖P‖ ≤ s⁻¹ := by
    apply P.opNorm_le_bound (le_of_lt (inv_pos.mpr hs))
    intro y
    have hfit := profile_fitted_norm_le D hD y
    have hgain' := hgain (P y)
    change s * ‖P y‖ ≤ ‖D (profilePseudoInverse D hD y)‖ at hgain'
    have hbound : s * ‖P y‖ ≤ ‖y‖ := hgain'.trans hfit
    calc
      ‖P y‖ ≤ ‖y‖ / s := (le_div_iff₀ hs).2 (by nlinarith)
      _ = s⁻¹ * ‖y‖ := by field_simp
  have hmul : s * ‖P‖ ≤ 1 := by
    calc
      s * ‖P‖ ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hPinv hs.le
      _ = 1 := by field_simp
  change s ≤ ‖P‖⁻¹
  rw [inv_eq_one_div]
  exact (le_div_iff₀ hP).2 (by simpa using hmul)

/-- The source's nominal inverse error evaluated at the actual maximal
uniform lower gain, with no external gain certificate. -/
theorem nominal_calibration_error_at_smallest_gain
    [Nontrivial X] (D E : X →ₗ[ℝ] Y)
    (hD : Function.Injective D) (q : X) (e : Y) :
    ‖profilePseudoInverse D hD ((D + E) q + e) - q‖ ≤
      (‖e‖ + ‖E.toContinuousLinearMap‖ * ‖q‖) /
        profileSmallestGain D hD := by
  obtain ⟨hs, hgain⟩ := profile_smallest_gain_contract D hD
  exact nominal_calibration_error_div_bound D E hD
    (profileSmallestGain D hD) hs hgain q e

/-- The source's calibrated full-rank and noise-only clauses at that same
smallest singular gain. -/
theorem calibrated_noise_error_at_smallest_gain
    [Nontrivial X] (D E : X →ₗ[ℝ] Y)
    (hD : Function.Injective D)
    (hsmall : ‖E.toContinuousLinearMap‖ < profileSmallestGain D hD)
    (q : X) (e : Y) :
    let hcal : Function.Injective (D + E) :=
      calibrated_design_injective D E (profileSmallestGain D hD)
        (profile_smallest_gain_contract D hD).2 hsmall
    ‖profilePseudoInverse (D + E) hcal ((D + E) q + e) - q‖ ≤
      ‖e‖ / (profileSmallestGain D hD -
        ‖E.toContinuousLinearMap‖) := by
  dsimp
  exact calibrated_noise_error_div_bound D E
    (profileSmallestGain D hD)
    (profile_smallest_gain_contract D hD).2 hsmall q e

end Continuance.OrbitalQuadrupole
