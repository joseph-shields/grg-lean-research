import Continuance.ReciprocalRadiation.CriticalBranches

/-!
# PUB07: source hyperbolic family below the radiation threshold

The normalized variable is `u = 2H(t-tB)` and `q = √r` with `0<q<1`.
Theorems below keep the dimensionless phase separate from physical time.
-/

namespace Continuance.ReciprocalRadiation

/-- Source Eq. (20), divided by the positive Einstein-static squared radius. -/
noncomputable def subcriticalNormalizedRadius (q u : ℝ) : ℝ :=
  1 - Real.cosh u + q * Real.sinh u

/-- The printed dimensionless turning time. -/
noncomputable def subcriticalTurn (q : ℝ) : ℝ := Real.artanh q

theorem subcritical_turn_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < subcriticalTurn q := by
  unfold subcriticalTurn
  exact Real.artanh_pos ⟨hq0, hq1⟩

private theorem subcritical_shifted_form
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) :
    subcriticalNormalizedRadius q u =
      (Real.cosh (subcriticalTurn q) -
        Real.cosh (u - subcriticalTurn q)) /
        Real.cosh (subcriticalTurn q) := by
  let v := subcriticalTurn q
  have hi : q ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hq1⟩
  have hq : q = Real.sinh v / Real.cosh v := by
    simpa [v, subcriticalTurn, Real.tanh_eq_sinh_div_cosh] using
      (Real.tanh_artanh hi).symm
  have hc : Real.cosh v ≠ 0 := ne_of_gt (Real.cosh_pos v)
  change 1 - Real.cosh u + q * Real.sinh u =
    (Real.cosh v - Real.cosh (u - v)) / Real.cosh v
  rw [Real.cosh_sub]
  calc
    1 - Real.cosh u + q * Real.sinh u =
        1 - Real.cosh u + (Real.sinh v / Real.cosh v) * Real.sinh u := by
      conv_lhs => rw [hq]
    _ = (Real.cosh v -
          (Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v)) /
            Real.cosh v := by
      field_simp [hc]
      ring

theorem subcritical_radius_zero_at_bang (q : ℝ) :
    subcriticalNormalizedRadius q 0 = 0 := by
  simp [subcriticalNormalizedRadius]

theorem subcritical_radius_zero_at_recollapse
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    subcriticalNormalizedRadius q (2 * subcriticalTurn q) = 0 := by
  rw [subcritical_shifted_form hq0 hq1]
  have h : 2 * subcriticalTurn q - subcriticalTurn q = subcriticalTurn q := by ring
  rw [h, sub_self, zero_div]

theorem subcritical_radius_pos_between
    {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 < u) (huend : u < 2 * subcriticalTurn q) :
    0 < subcriticalNormalizedRadius q u := by
  let v := subcriticalTurn q
  have hv : 0 < v := subcritical_turn_pos hq0 hq1
  have habs : |u - v| < |v| := by
    rw [abs_of_pos hv]
    apply abs_lt.mpr
    constructor <;> linarith
  have hc : Real.cosh (u - v) < Real.cosh v := Real.cosh_lt_cosh.mpr habs
  rw [subcritical_shifted_form hq0 hq1]
  exact div_pos (sub_pos.mpr hc) (Real.cosh_pos v)

theorem subcritical_radius_hasDerivAt (q u : ℝ) :
    HasDerivAt (subcriticalNormalizedRadius q)
      (-Real.sinh u + q * Real.cosh u) u := by
  convert ((Real.hasDerivAt_cosh u).const_sub 1).add
    ((Real.hasDerivAt_sinh u).const_mul q) using 1
  · funext x
    simp [subcriticalNormalizedRadius]

theorem subcritical_normalized_energy (q u : ℝ) :
    (-Real.sinh u + q * Real.cosh u)^2 =
      (subcriticalNormalizedRadius q u - 1)^2 + q^2 - 1 := by
  have hid := Real.cosh_sq_sub_sinh_sq u
  unfold subcriticalNormalizedRadius
  calc
    (-Real.sinh u + q * Real.cosh u)^2 =
        (1 - Real.cosh u + q * Real.sinh u - 1)^2 +
          (q^2 - 1) * ((Real.cosh u)^2 - (Real.sinh u)^2) := by ring
    _ = (1 - Real.cosh u + q * Real.sinh u - 1)^2 + q^2 - 1 := by
      rw [hid]
      ring

theorem subcritical_normalized_acceleration (q u : ℝ) :
    HasDerivAt (fun s => -Real.sinh s + q * Real.cosh s)
      (subcriticalNormalizedRadius q u - 1) u := by
  convert (Real.hasDerivAt_sinh u).neg.add
    ((Real.hasDerivAt_cosh u).const_mul q) using 1
  unfold subcriticalNormalizedRadius
  ring

theorem subcritical_radius_derivative_at_turn
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (subcriticalNormalizedRadius q) 0 (subcriticalTurn q) := by
  have hi : q ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hq1⟩
  have hq : q = Real.sinh (subcriticalTurn q) /
      Real.cosh (subcriticalTurn q) := by
    simpa [subcriticalTurn, Real.tanh_eq_sinh_div_cosh] using
      (Real.tanh_artanh hi).symm
  have hc : Real.cosh (subcriticalTurn q) ≠ 0 :=
    ne_of_gt (Real.cosh_pos _)
  convert subcritical_radius_hasDerivAt q (subcriticalTurn q) using 1
  calc
    0 = -Real.sinh (subcriticalTurn q) +
        (Real.sinh (subcriticalTurn q) /
          Real.cosh (subcriticalTurn q)) *
          Real.cosh (subcriticalTurn q) := by
      field_simp [hc]
      ring
    _ = -Real.sinh (subcriticalTurn q) +
        q * Real.cosh (subcriticalTurn q) := by rw [← hq]

theorem subcritical_radius_at_turn_pos
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < subcriticalNormalizedRadius q (subcriticalTurn q) := by
  have hv := subcritical_turn_pos hq0 hq1
  exact subcritical_radius_pos_between hq0 hq1 hv (by linarith)

theorem subcritical_radius_neg_after_recollapse
    {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu : 2 * subcriticalTurn q < u) :
    subcriticalNormalizedRadius q u < 0 := by
  let v := subcriticalTurn q
  have hv : 0 < v := subcritical_turn_pos hq0 hq1
  have hvsub : 0 < u - v := by linarith
  have habs : |v| < |u - v| := by
    rw [abs_of_pos hv, abs_of_pos hvsub]
    linarith
  have hc : Real.cosh v < Real.cosh (u - v) := Real.cosh_lt_cosh.mpr habs
  rw [subcritical_shifted_form hq0 hq1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hc) (Real.cosh_pos v)

theorem subcritical_radius_max_at_turn
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) :
    subcriticalNormalizedRadius q u ≤
      subcriticalNormalizedRadius q (subcriticalTurn q) := by
  let v := subcriticalTurn q
  rw [subcritical_shifted_form hq0 hq1,
    subcritical_shifted_form hq0 hq1]
  have hc : 0 < Real.cosh v := Real.cosh_pos v
  have hmin : 1 ≤ Real.cosh (u - v) := Real.one_le_cosh _
  have hzero : v - v = 0 := sub_self v
  rw [hzero, Real.cosh_zero]
  exact (div_le_div_iff_of_pos_right hc).mpr (by linarith)

/-- Source parameter `r=4mΛ/(9k²)`. -/
noncomputable def subcriticalRatio (m k Λ : ℝ) : ℝ :=
  4 * m * Λ / (9 * k^2)

/-- Source dimensionless proper-time coordinate. -/
noncomputable def subcriticalPhase (Λ tB t : ℝ) : ℝ :=
  2 * supercriticalH Λ * (t - tB)

/-- The actual squared-radius formula in source Eq. (20). -/
noncomputable def subcriticalSquaredRadius (m k Λ tB t : ℝ) : ℝ :=
  criticalRadiusSq k Λ *
    subcriticalNormalizedRadius (Real.sqrt (subcriticalRatio m k Λ))
      (subcriticalPhase Λ tB t)

theorem subcritical_ratio_between
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) :
    0 < subcriticalRatio m k Λ ∧ subcriticalRatio m k Λ < 1 := by
  have hden : 0 < 9 * k^2 := by positivity
  have hnum : 0 < 4 * m * Λ := by positivity
  have hlt : 4 * m * Λ < 9 * k^2 := by linarith
  unfold subcriticalRatio
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩

theorem subcritical_sqrt_ratio_between
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) :
    0 < Real.sqrt (subcriticalRatio m k Λ) ∧
      Real.sqrt (subcriticalRatio m k Λ) < 1 := by
  have hr := subcritical_ratio_between hm hk hΛ hsub
  exact ⟨Real.sqrt_pos.mpr hr.1,
    by simpa using Real.sqrt_lt_sqrt hr.1.le hr.2⟩

theorem subcritical_squared_radius_source_formula (m k Λ tB t : ℝ) :
    subcriticalSquaredRadius m k Λ tB t =
      criticalRadiusSq k Λ *
        (1 - Real.cosh (2 * supercriticalH Λ * (t - tB)) +
          Real.sqrt (4 * m * Λ / (9 * k^2)) *
            Real.sinh (2 * supercriticalH Λ * (t - tB))) := by
  rfl

theorem subcritical_squared_radius_pos_between
    {m k Λ tB t : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4)
    (hphase0 : 0 < subcriticalPhase Λ tB t)
    (hphaseEnd : subcriticalPhase Λ tB t <
      2 * subcriticalTurn (Real.sqrt (subcriticalRatio m k Λ))) :
    0 < subcriticalSquaredRadius m k Λ tB t := by
  have hq := subcritical_sqrt_ratio_between hm hk hΛ hsub
  have hE : 0 < criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  unfold subcriticalSquaredRadius
  exact mul_pos hE (subcritical_radius_pos_between hq.1 hq.2 hphase0 hphaseEnd)

/-- Proper time when the expanding subcritical branch turns. -/
noncomputable def subcriticalTurnTime (m k Λ tB : ℝ) : ℝ :=
  tB + subcriticalTurn (Real.sqrt (subcriticalRatio m k Λ)) /
    (2 * supercriticalH Λ)

/-- Proper time of the second zero of the source family. -/
noncomputable def subcriticalRecollapseTime (m k Λ tB : ℝ) : ℝ :=
  tB + subcriticalTurn (Real.sqrt (subcriticalRatio m k Λ)) /
    supercriticalH Λ

theorem subcritical_phase_at_turn_time
    {m k Λ : ℝ} (hΛ : 0 < Λ) (tB : ℝ) :
    subcriticalPhase Λ tB (subcriticalTurnTime m k Λ tB) =
      subcriticalTurn (Real.sqrt (subcriticalRatio m k Λ)) := by
  have hH : supercriticalH Λ ≠ 0 := ne_of_gt (supercritical_H_pos hΛ)
  unfold subcriticalPhase subcriticalTurnTime
  field_simp
  ring

theorem subcritical_phase_at_recollapse_time
    {m k Λ : ℝ} (hΛ : 0 < Λ) (tB : ℝ) :
    subcriticalPhase Λ tB (subcriticalRecollapseTime m k Λ tB) =
      2 * subcriticalTurn (Real.sqrt (subcriticalRatio m k Λ)) := by
  have hH : supercriticalH Λ ≠ 0 := ne_of_gt (supercritical_H_pos hΛ)
  unfold subcriticalPhase subcriticalRecollapseTime
  field_simp
  ring

theorem subcritical_squared_radius_at_bang (m k Λ tB : ℝ) :
    subcriticalSquaredRadius m k Λ tB tB = 0 := by
  simp [subcriticalSquaredRadius, subcriticalPhase,
    subcritical_radius_zero_at_bang]

theorem subcritical_squared_radius_at_recollapse
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) (tB : ℝ) :
    subcriticalSquaredRadius m k Λ tB
      (subcriticalRecollapseTime m k Λ tB) = 0 := by
  have hq := subcritical_sqrt_ratio_between hm hk hΛ hsub
  unfold subcriticalSquaredRadius
  rw [subcritical_phase_at_recollapse_time hΛ tB,
    subcritical_radius_zero_at_recollapse hq.1 hq.2, mul_zero]

theorem subcritical_squared_radius_turns
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) (tB : ℝ) :
    HasDerivAt (subcriticalSquaredRadius m k Λ tB) 0
      (subcriticalTurnTime m k Λ tB) := by
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let T := subcriticalTurnTime m k Λ tB
  have hq := subcritical_sqrt_ratio_between hm hk hΛ hsub
  have hphase : HasDerivAt (subcriticalPhase Λ tB)
      (2 * supercriticalH Λ) T := by
    convert ((hasDerivAt_id T).sub_const tB).const_mul
      (2 * supercriticalH Λ) using 1
    · funext s
      rfl
    · ring
  have hT : subcriticalPhase Λ tB T = subcriticalTurn q :=
    subcritical_phase_at_turn_time hΛ tB
  have hnorm := subcritical_radius_derivative_at_turn hq.1 hq.2
  rw [← hT] at hnorm
  have hcomp := hnorm.comp T hphase
  have hscaled := hcomp.const_mul (criticalRadiusSq k Λ)
  convert hscaled using 1
  · funext s
    rfl
  · ring

theorem subcritical_squared_radius_max_at_turn
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) (tB t : ℝ) :
    subcriticalSquaredRadius m k Λ tB t ≤
      subcriticalSquaredRadius m k Λ tB
        (subcriticalTurnTime m k Λ tB) := by
  have hq := subcritical_sqrt_ratio_between hm hk hΛ hsub
  have hE : 0 ≤ criticalRadiusSq k Λ := by
    unfold criticalRadiusSq
    positivity
  unfold subcriticalSquaredRadius
  rw [subcritical_phase_at_turn_time hΛ tB]
  exact mul_le_mul_of_nonneg_left
    (subcritical_radius_max_at_turn hq.1 hq.2 _) hE

theorem subcritical_squared_radius_pos_physical_interval
    {m k Λ tB t : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4)
    (ht0 : tB < t) (htend : t < subcriticalRecollapseTime m k Λ tB) :
    0 < subcriticalSquaredRadius m k Λ tB t := by
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let v := subcriticalTurn q
  let H := supercriticalH Λ
  have hH : 0 < H := supercritical_H_pos hΛ
  have hphase0 : 0 < subcriticalPhase Λ tB t := by
    unfold subcriticalPhase
    exact mul_pos (by positivity) (sub_pos.mpr ht0)
  have htend' : t - tB < v / H := by
    change t < tB + v / H at htend
    linarith
  have hphaseEnd : subcriticalPhase Λ tB t < 2 * v := by
    have hmul : 0 < 2 * H := by positivity
    have hratio : 2 * H * (v / H) = 2 * v := by
      field_simp [ne_of_gt hH]
    change 2 * H * (t - tB) < 2 * v
    calc
      2 * H * (t - tB) < 2 * H * (v / H) :=
        mul_lt_mul_of_pos_left htend' hmul
      _ = 2 * v := hratio
  exact subcritical_squared_radius_pos_between hm hk hΛ hsub
    hphase0 hphaseEnd

/-- Exact proper-time derivative of the source squared-radius family. -/
noncomputable def subcriticalSquaredVelocity (m k Λ tB t : ℝ) : ℝ :=
  criticalRadiusSq k Λ * (2 * supercriticalH Λ) *
    (-Real.sinh (subcriticalPhase Λ tB t) +
      Real.sqrt (subcriticalRatio m k Λ) *
        Real.cosh (subcriticalPhase Λ tB t))

private theorem subcritical_phase_hasDerivAt (Λ tB t : ℝ) :
    HasDerivAt (subcriticalPhase Λ tB)
      (2 * supercriticalH Λ) t := by
  convert ((hasDerivAt_id t).sub_const tB).const_mul
    (2 * supercriticalH Λ) using 1
  · funext s
    rfl
  · ring

theorem subcritical_squared_radius_hasDerivAt (m k Λ tB t : ℝ) :
    HasDerivAt (subcriticalSquaredRadius m k Λ tB)
      (subcriticalSquaredVelocity m k Λ tB t) t := by
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let u := subcriticalPhase Λ tB t
  have hnorm := (subcritical_radius_hasDerivAt q u).comp t
    (subcritical_phase_hasDerivAt Λ tB t)
  have hscaled := hnorm.const_mul (criticalRadiusSq k Λ)
  convert hscaled using 1
  · funext s
    rfl
  · unfold subcriticalSquaredVelocity
    ring

theorem subcritical_squared_radius_energy
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) (tB t : ℝ) :
    (subcriticalSquaredVelocity m k Λ tB t)^2 =
      4 * (supercriticalH Λ)^2 *
        ((subcriticalSquaredRadius m k Λ tB t - criticalRadiusSq k Λ)^2 +
          (criticalRadiusSq k Λ)^2 * (subcriticalRatio m k Λ - 1)) := by
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let u := subcriticalPhase Λ tB t
  let E := criticalRadiusSq k Λ
  let H := supercriticalH Λ
  have hr := subcritical_ratio_between hm hk hΛ hsub
  have hq : q^2 = subcriticalRatio m k Λ := Real.sq_sqrt hr.1.le
  have henergy := subcritical_normalized_energy q u
  change (E * (2 * H) * (-Real.sinh u + q * Real.cosh u))^2 =
    4 * H^2 *
      ((E * subcriticalNormalizedRadius q u - E)^2 +
        E^2 * (subcriticalRatio m k Λ - 1))
  calc
    (E * (2 * H) * (-Real.sinh u + q * Real.cosh u))^2 =
        E^2 * (4 * H^2) * (-Real.sinh u + q * Real.cosh u)^2 := by ring
    _ = E^2 * (4 * H^2) *
          ((subcriticalNormalizedRadius q u - 1)^2 + q^2 - 1) := by
      rw [henergy]
    _ = 4 * H^2 *
          ((E * subcriticalNormalizedRadius q u - E)^2 +
            E^2 * (subcriticalRatio m k Λ - 1)) := by
      rw [← hq]
      ring

theorem subcritical_squared_velocity_hasDerivAt (m k Λ tB t : ℝ) :
    HasDerivAt (subcriticalSquaredVelocity m k Λ tB)
      (4 * (supercriticalH Λ)^2 *
        (subcriticalSquaredRadius m k Λ tB t - criticalRadiusSq k Λ)) t := by
  let q := Real.sqrt (subcriticalRatio m k Λ)
  let u := subcriticalPhase Λ tB t
  let E := criticalRadiusSq k Λ
  let H := supercriticalH Λ
  have hnorm := (subcritical_normalized_acceleration q u).comp t
    (subcritical_phase_hasDerivAt Λ tB t)
  have hscaled := hnorm.const_mul (E * (2 * H))
  convert hscaled using 1
  · funext s
    rfl
  · change 4 * H^2 * (E * subcriticalNormalizedRadius q u - E) =
      E * (2 * H) * ((subcriticalNormalizedRadius q u - 1) * (2 * H))
    ring

theorem subcritical_energy_algebra
    {m k Λ : ℝ} (hk : 0 < k) (hΛ : 0 < Λ) (x : ℝ) :
    (supercriticalH Λ)^2 *
      ((x - criticalRadiusSq k Λ)^2 +
        (criticalRadiusSq k Λ)^2 * (subcriticalRatio m k Λ - 1)) =
      m / 3 - k * x + Λ / 3 * x^2 := by
  have hH := supercritical_H_sq Λ (le_of_lt hΛ)
  rw [hH]
  unfold criticalRadiusSq subcriticalRatio
  field_simp [ne_of_gt hk, ne_of_gt hΛ]
  ring

theorem subcritical_squared_radius_physical_energy
    {m k Λ : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4) (tB t : ℝ) :
    (deriv (subcriticalSquaredRadius m k Λ tB) t)^2 / 4 =
      m / 3 - k * subcriticalSquaredRadius m k Λ tB t +
        Λ / 3 * (subcriticalSquaredRadius m k Λ tB t)^2 := by
  rw [(subcritical_squared_radius_hasDerivAt m k Λ tB t).deriv,
    subcritical_squared_radius_energy hm hk hΛ hsub tB t]
  have henergy := subcritical_energy_algebra (m := m) hk hΛ
    (subcriticalSquaredRadius m k Λ tB t)
  nlinarith [henergy]

/-- Positive scale factor of the source family on its finite physical interval. -/
noncomputable def subcriticalRadius (m k Λ tB t : ℝ) : ℝ :=
  Real.sqrt (subcriticalSquaredRadius m k Λ tB t)

theorem subcritical_radius_friedmann
    {m k Λ tB t : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4)
    (ht0 : tB < t) (htend : t < subcriticalRecollapseTime m k Λ tB) :
    (subcriticalRadius m k Λ tB t)^2 *
        (deriv (subcriticalRadius m k Λ tB) t)^2 =
      radiationPotential m k Λ (subcriticalRadius m k Λ tB t) := by
  have hx := subcritical_squared_radius_pos_physical_interval hm hk hΛ hsub
    ht0 htend
  have hxd :=
    (subcritical_squared_radius_hasDerivAt m k Λ tB t).differentiableAt.hasDerivAt
  change (Real.sqrt (subcriticalSquaredRadius m k Λ tB t))^2 *
      (deriv (fun s => Real.sqrt (subcriticalSquaredRadius m k Λ tB s)) t)^2 =
    radiationPotential m k Λ (Real.sqrt (subcriticalSquaredRadius m k Λ tB t))
  exact sqrt_radius_friedmann_of_energy
    (subcriticalSquaredRadius m k Λ tB) hx hxd
    (subcritical_squared_radius_physical_energy hm hk hΛ hsub tB t)

theorem subcritical_radius_acceleration
    {m k Λ tB t : ℝ} (hm : 0 < m) (hk : 0 < k) (hΛ : 0 < Λ)
    (hsub : m * Λ < 9 * k^2 / 4)
    (ht0 : tB < t) (htend : t < subcriticalRecollapseTime m k Λ tB) :
    deriv (deriv (subcriticalRadius m k Λ tB)) t /
        subcriticalRadius m k Λ tB t =
      Λ / 3 - m / (3 * (subcriticalRadius m k Λ tB t)^4) := by
  let x := subcriticalSquaredRadius m k Λ tB
  let U : Set ℝ := Set.Ioo tB (subcriticalRecollapseTime m k Λ tB)
  have hpos : ∀ s ∈ U, 0 < x s := by
    intro s hs
    exact subcritical_squared_radius_pos_physical_interval hm hk hΛ hsub
      hs.1 hs.2
  have hxd : ∀ s ∈ U, HasDerivAt x (deriv x s) s := by
    intro s _
    exact (subcritical_squared_radius_hasDerivAt m k Λ tB s).differentiableAt.hasDerivAt
  have hderiv_eq : deriv x = subcriticalSquaredVelocity m k Λ tB := by
    funext s
    exact (subcritical_squared_radius_hasDerivAt m k Λ tB s).deriv
  have hxpp : HasDerivAt (deriv x)
      (4 * (supercriticalH Λ)^2 * (x t - criticalRadiusSq k Λ)) t := by
    rw [hderiv_eq]
    exact subcritical_squared_velocity_hasDerivAt m k Λ tB t
  change deriv (deriv (fun s => Real.sqrt (x s))) t /
      Real.sqrt (x t) =
    Λ / 3 - m / (3 * (Real.sqrt (x t))^4)
  exact sqrt_radius_acceleration_of_energy x U isOpen_Ioo
    ⟨ht0, htend⟩ hΛ hpos hxd hxpp
    (supercritical_H_sq Λ (le_of_lt hΛ)) rfl
    (subcritical_squared_radius_physical_energy hm hk hΛ hsub tB t)

end Continuance.ReciprocalRadiation
