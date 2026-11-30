import Continuance.ReciprocalRadiation.AlternativeNormalization
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# PUB07: local signed inverse-scale continuation

This treats the homogeneous conformal-time scalar equation in Section 5.
The polynomial and its square root are used only on a neighborhood where
the polynomial is positive. Physical scale factors use disjoint domains.
-/

namespace Continuance.ReciprocalRadiation

/-- The polynomial under the square root in the source inverse-scale ODE. -/
noncomputable def inverseRadiationPolynomial (m k Λ s : ℝ) : ℝ :=
  Λ / 3 - k * s^2 + m / 3 * s^4

/-- The expanding-future signed inverse-scale vector field. -/
noncomputable def signedInverseField (m k Λ s : ℝ) : ℝ :=
  -Real.sqrt (inverseRadiationPolynomial m k Λ s)

theorem inverse_radiation_polynomial_zero (m k Λ : ℝ) :
    inverseRadiationPolynomial m k Λ 0 = Λ / 3 := by
  simp [inverseRadiationPolynomial]

theorem signed_inverse_field_zero
    {m k Λ : ℝ} (_hΛ : 0 ≤ Λ) :
    signedInverseField m k Λ 0 = -supercriticalH Λ := by
  simp [signedInverseField, inverse_radiation_polynomial_zero, supercriticalH]

theorem signed_inverse_field_smooth_at_zero
    {m k Λ : ℝ} (hΛ : 0 < Λ) :
    ContDiffAt ℝ ⊤ (signedInverseField m k Λ) 0 := by
  have hp : ContDiffAt ℝ ⊤ (inverseRadiationPolynomial m k Λ) 0 := by
    unfold inverseRadiationPolynomial
    fun_prop
  have hp0 : inverseRadiationPolynomial m k Λ 0 ≠ 0 := by
    rw [inverse_radiation_polynomial_zero]
    positivity
  change ContDiffAt ℝ ⊤
    (fun s : ℝ => -Real.sqrt (inverseRadiationPolynomial m k Λ s)) 0
  exact (hp.sqrt hp0).neg

theorem signed_inverse_field_contDiffAt_zero
    {m k Λ : ℝ} (hΛ : 0 < Λ) :
    ContDiffAt ℝ 1 (signedInverseField m k Λ) 0 :=
  (signed_inverse_field_smooth_at_zero (m := m) (k := k) hΛ).of_le le_top

theorem signed_inverse_local_solution
    {m k Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ (s : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ s 0 = 0 ∧
      ∀ η ∈ Set.Ioo (-ε) ε,
        HasDerivAt s (signedInverseField m k Λ (s η)) η := by
  obtain ⟨s, hs0, ε, hε, hs⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (signed_inverse_field_contDiffAt_zero (m := m) (k := k) hΛ) 0
  exact ⟨s, ε, hε, hs0, by simpa using hs⟩

/-- A local signed solution has positive old inverse radius before the
crossover and negative signed inverse radius afterward. -/
theorem signed_inverse_local_crossing
    {m k Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ (s : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ s 0 = 0 ∧
      (∀ η ∈ Set.Ioo (-ε) ε,
        HasDerivAt s (signedInverseField m k Λ (s η)) η ∧
        0 < inverseRadiationPolynomial m k Λ (s η)) ∧
      (∀ η ∈ Set.Ioo (-ε) 0, 0 < s η) ∧
      (∀ η ∈ Set.Ioo 0 ε, s η < 0) := by
  obtain ⟨s, ε₀, hε₀, hs0, hs⟩ :=
    signed_inverse_local_solution (m := m) (k := k) hΛ
  have hp0 : 0 < inverseRadiationPolynomial m k Λ 0 := by
    rw [inverse_radiation_polynomial_zero]
    positivity
  have hcontp : ContinuousAt (inverseRadiationPolynomial m k Λ) 0 := by
    unfold inverseRadiationPolynomial
    fun_prop
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := by
    constructor <;> linarith
  have hconts : ContinuousAt s 0 := (hs 0 hzero_mem).continuousAt
  have hcontp' : ContinuousAt (inverseRadiationPolynomial m k Λ) (s 0) := by
    simpa [hs0] using hcontp
  have hcontcomp : ContinuousAt
      (fun η => inverseRadiationPolynomial m k Λ (s η)) 0 := by
    exact hcontp'.comp hconts
  have hpos_event : ∀ᶠ η in nhds (0 : ℝ),
      0 < inverseRadiationPolynomial m k Λ (s η) :=
    hcontcomp.eventually (by simpa [hs0] using eventually_gt_nhds hp0)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (show {η : ℝ |
      0 < inverseRadiationPolynomial m k Λ (s η)} ∈ nhds 0 from hpos_event)
  let ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  have hlocal : ∀ η ∈ Set.Ioo (-ε) ε,
      HasDerivAt s (signedInverseField m k Λ (s η)) η ∧
      0 < inverseRadiationPolynomial m k Λ (s η) := by
    intro η hη
    have hε₀' : ε ≤ ε₀ := min_le_left _ _
    have hδ' : ε ≤ δ := min_le_right _ _
    have hη₀ : η ∈ Set.Ioo (-ε₀) ε₀ := by
      constructor <;> linarith [hη.1, hη.2]
    have hηδ : η ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have habs : |η| < δ := abs_lt.mpr (by constructor <;> linarith [hη.1, hη.2])
      simpa using habs
    exact ⟨hs η hη₀, hball hηδ⟩
  have hcont : ContinuousOn s (Set.Ioo (-ε) ε) := by
    intro η hη
    exact (hlocal η hη).1.continuousAt.continuousWithinAt
  have hderivneg : ∀ η ∈ interior (Set.Ioo (-ε) ε), deriv s η < 0 := by
    intro η hη
    rw [interior_Ioo] at hη
    rw [(hlocal η hη).1.deriv]
    unfold signedInverseField
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hlocal η hη).2)
  have hanti : StrictAntiOn s (Set.Ioo (-ε) ε) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont hderivneg
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    constructor <;> linarith
  refine ⟨s, ε, hε, hs0, hlocal, ?_, ?_⟩
  · intro η hη
    have hη' : η ∈ Set.Ioo (-ε) ε := ⟨hη.1, by linarith [hη.2]⟩
    have hlt := hanti hη' hzero hη.2
    simpa [hs0] using hlt
  · intro η hη
    have hη' : η ∈ Set.Ioo (-ε) ε := ⟨by linarith [hη.1], hη.2⟩
    have hlt := hanti hzero hη' hη.1
    simpa [hs0] using hlt

/-- Positive next-side scale factor is defined only where the signed field
has crossed below zero. -/
noncomputable def signedNextRadius (b s : ℝ) : ℝ := -b * s

noncomputable def signedOldRadius (s : ℝ) : ℝ := 1 / s

theorem signed_old_radius_hasDerivAt
    {s : ℝ → ℝ} {m k Λ η : ℝ}
    (hsne : s η ≠ 0)
    (hs : HasDerivAt s (signedInverseField m k Λ (s η)) η) :
    HasDerivAt (fun ξ => signedOldRadius (s ξ))
      (Real.sqrt (inverseRadiationPolynomial m k Λ (s η)) / (s η)^2) η := by
  convert hs.inv hsne using 1
  · funext ξ
    simp [signedOldRadius]
  · unfold signedInverseField
    ring

theorem signed_old_radius_energy
    {m k Λ s : ℝ} (hsne : s ≠ 0)
    (hp : 0 ≤ inverseRadiationPolynomial m k Λ s) :
    (Real.sqrt (inverseRadiationPolynomial m k Λ s) / s^2)^2 =
      radiationPotential m k Λ (signedOldRadius s) := by
  rw [div_pow, Real.sq_sqrt hp]
  unfold inverseRadiationPolynomial radiationPotential signedOldRadius
  field_simp [hsne]
  ring

theorem signed_old_radius_speed_pos
    {m k Λ s : ℝ} (hsne : s ≠ 0)
    (hp : 0 < inverseRadiationPolynomial m k Λ s) :
    0 < Real.sqrt (inverseRadiationPolynomial m k Λ s) / s^2 := by
  exact div_pos (Real.sqrt_pos.mpr hp) (sq_pos_of_ne_zero hsne)

theorem signed_next_radius_pos
    {b s : ℝ} (hb : 0 < b) (hs : s < 0) :
    0 < signedNextRadius b s := by
  unfold signedNextRadius
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hb) hs

theorem signed_next_radius_speed_pos
    {m k Λ b s : ℝ} (hb : 0 < b)
    (hp : 0 < inverseRadiationPolynomial m k Λ s) :
    0 < b * Real.sqrt (inverseRadiationPolynomial m k Λ s) := by
  exact mul_pos hb (Real.sqrt_pos.mpr hp)

theorem signed_next_radius_hasDerivAt
    {s : ℝ → ℝ} {m k Λ b η : ℝ}
    (hs : HasDerivAt s (signedInverseField m k Λ (s η)) η) :
    HasDerivAt (fun ξ => signedNextRadius b (s ξ))
      (b * Real.sqrt (inverseRadiationPolynomial m k Λ (s η))) η := by
  convert hs.const_mul (-b) using 1
  · funext ξ
    rfl
  · unfold signedInverseField
    ring

/-- The signed next radius obeys the reciprocal squared conformal equation
where the inverse-scale square root is real. -/
theorem signed_next_radius_energy
    {m k Λ b s : ℝ} (hb : b ≠ 0)
    (hp : 0 ≤ inverseRadiationPolynomial m k Λ s) :
    (b * Real.sqrt (inverseRadiationPolynomial m k Λ s))^2 =
      radiationPotential (b^2 * Λ) k (reciprocalFutureLambda m b)
        (signedNextRadius b s) := by
  rw [mul_pow, Real.sq_sqrt hp]
  unfold inverseRadiationPolynomial radiationPotential
    reciprocalFutureLambda signedNextRadius
  field_simp [hb]

theorem signed_next_radius_energy_alternative
    {m k Λ s : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (hp : 0 ≤ inverseRadiationPolynomial m k Λ s) :
    (alternativeBridgeScale m Λ *
      Real.sqrt (inverseRadiationPolynomial m k Λ s))^2 =
      radiationPotential m k Λ
        (signedNextRadius (alternativeBridgeScale m Λ) s) := by
  have hb := alternative_bridge_scale_pos hm hΛ
  have hmap := alternative_parameters_preserved hm hΛ
  rw [signed_next_radius_energy (ne_of_gt hb) hp,
    hmap.1, hmap.2]

/-- Next proper time measured from the local crossover. -/
noncomputable def signedNextProperTime (b : ℝ) (s : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..η, signedNextRadius b (s ξ)

theorem signed_next_proper_time_hasDerivAt
    {s : ℝ → ℝ} {b ε η : ℝ}
    (_hε : 0 < ε) (hη : 0 < η) (hηε : η < ε)
    (hs : ∀ ξ ∈ Set.Ioo (-ε) ε, ContinuousAt s ξ) :
    HasDerivAt (signedNextProperTime b s)
      (signedNextRadius b (s η)) η := by
  let f : ℝ → ℝ := fun ξ => signedNextRadius b (s ξ)
  have hf : ∀ ξ ∈ Set.Ioo (-ε) ε, ContinuousAt f ξ := by
    intro ξ hξ
    change ContinuousAt (fun z => -b * s z) ξ
    exact (hs ξ hξ).const_mul (-b)
  have hηloc : η ∈ Set.Ioo (-ε) ε := ⟨by linarith, hηε⟩
  have hcont : ContinuousOn f (Set.uIcc 0 η) := by
    rw [Set.uIcc_of_le (le_of_lt hη)]
    intro ξ hξ
    have hξloc : ξ ∈ Set.Ioo (-ε) ε := by
      constructor <;> linarith [hξ.1, hξ.2]
    exact (hf ξ hξloc).continuousWithinAt
  have hint : IntervalIntegrable f MeasureTheory.volume 0 η :=
    hcont.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (nhds η)
      MeasureTheory.volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hf η hηloc
  change HasDerivAt (fun u => ∫ ξ in (0 : ℝ)..u, f ξ) (f η) η
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hf η hηloc)

/-- Solutions through the same signed crossover value agree on some
neighborhood of the crossover. This is local homogeneous ODE uniqueness. -/
theorem signed_inverse_local_unique
    {m k Λ : ℝ} (hΛ : 0 < Λ)
    {s₁ s₂ : ℝ → ℝ} (hs₁0 : s₁ 0 = 0) (hs₂0 : s₂ 0 = 0)
    (hs₁ : ∀ᶠ η in nhds (0 : ℝ),
      HasDerivAt s₁ (signedInverseField m k Λ (s₁ η)) η)
    (hs₂ : ∀ᶠ η in nhds (0 : ℝ),
      HasDerivAt s₂ (signedInverseField m k Λ (s₂ η)) η) :
    s₁ =ᶠ[nhds (0 : ℝ)] s₂ := by
  obtain ⟨K, U, hU, hLip⟩ :=
    ContDiffAt.exists_lipschitzOnWith
      (signed_inverse_field_contDiffAt_zero (m := m) (k := k) hΛ)
  have hcont₁ : ContinuousAt s₁ 0 := hs₁.self_of_nhds.continuousAt
  have hcont₂ : ContinuousAt s₂ 0 := hs₂.self_of_nhds.continuousAt
  have hstay₁ : ∀ᶠ η in nhds (0 : ℝ), s₁ η ∈ U :=
    hcont₁.eventually (by simpa [hs₁0] using hU)
  have hstay₂ : ∀ᶠ η in nhds (0 : ℝ), s₂ η ∈ U :=
    hcont₂.eventually (by simpa [hs₂0] using hU)
  have hLipEvent : ∀ᶠ η in nhds (0 : ℝ),
      LipschitzOnWith K (fun x => signedInverseField m k Λ x) U :=
    Filter.Eventually.of_forall (fun _ => hLip)
  exact ODE_solution_unique_of_eventually
    (v := fun _ x => signedInverseField m k Λ x)
    (s := fun _ => U) hLipEvent (hs₁.and hstay₁) (hs₂.and hstay₂)
    (hs₁0.trans hs₂0.symm)

theorem signed_next_proper_time_zero (b : ℝ) (s : ℝ → ℝ) :
    signedNextProperTime b s 0 = 0 := by
  simp [signedNextProperTime]

/-- The source Section 5 homogeneous signed crossing with Tod's positive
bridge scale. Existence and uniqueness are local near `η=0`; the next-side
physical radius is positive and expanding there. -/
theorem alternative_local_signed_continuation
    {m k Λ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) :
    ∃ (s : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ s 0 = 0 ∧
      HasDerivAt s (-supercriticalH Λ) 0 ∧
      (∀ η ∈ Set.Ioo (-ε) 0,
        0 < signedOldRadius (s η) ∧
        HasDerivAt (fun ξ => signedOldRadius (s ξ))
          (Real.sqrt (inverseRadiationPolynomial m k Λ (s η)) / (s η)^2) η ∧
        (Real.sqrt (inverseRadiationPolynomial m k Λ (s η)) / (s η)^2)^2 =
          radiationPotential m k Λ (signedOldRadius (s η))) ∧
      (∀ η ∈ Set.Ioo 0 ε,
        0 < signedNextRadius (alternativeBridgeScale m Λ) (s η) ∧
        0 < alternativeBridgeScale m Λ *
          Real.sqrt (inverseRadiationPolynomial m k Λ (s η)) ∧
        HasDerivAt
          (fun ξ => signedNextRadius (alternativeBridgeScale m Λ) (s ξ))
          (alternativeBridgeScale m Λ *
            Real.sqrt (inverseRadiationPolynomial m k Λ (s η))) η ∧
        (alternativeBridgeScale m Λ *
          Real.sqrt (inverseRadiationPolynomial m k Λ (s η)))^2 =
          radiationPotential m k Λ
            (signedNextRadius (alternativeBridgeScale m Λ) (s η)) ∧
        HasDerivAt (signedNextProperTime (alternativeBridgeScale m Λ) s)
          (signedNextRadius (alternativeBridgeScale m Λ) (s η)) η) := by
  obtain ⟨s, ε, hε, hs0, hlocal, hold, hnext⟩ :=
    signed_inverse_local_crossing (m := m) (k := k) hΛ
  have hb := alternative_bridge_scale_pos hm hΛ
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    constructor <;> linarith
  have hderivZero : HasDerivAt s (-supercriticalH Λ) 0 := by
    simpa [hs0, signed_inverse_field_zero (le_of_lt hΛ)] using
      (hlocal 0 hzero).1
  refine ⟨s, ε, hε, hs0, hderivZero, ?_, ?_⟩
  · intro η hη
    have hηloc : η ∈ Set.Ioo (-ε) ε := ⟨hη.1, by linarith [hη.2]⟩
    have hspos := hold η hη
    have hp := (hlocal η hηloc).2
    refine ⟨one_div_pos.mpr hspos,
      signed_old_radius_hasDerivAt (ne_of_gt hspos) (hlocal η hηloc).1,
      signed_old_radius_energy (ne_of_gt hspos) hp.le⟩
  · intro η hη
    have hηloc : η ∈ Set.Ioo (-ε) ε := ⟨by linarith [hη.1], hη.2⟩
    have hsderiv := (hlocal η hηloc).1
    have hp := (hlocal η hηloc).2
    refine ⟨signed_next_radius_pos hb (hnext η hη),
      signed_next_radius_speed_pos hb hp,
      signed_next_radius_hasDerivAt hsderiv,
      signed_next_radius_energy_alternative hm hΛ hp.le, ?_⟩
    exact signed_next_proper_time_hasDerivAt hε hη.1 hη.2
      (fun ξ hξ => (hlocal ξ hξ).1.continuousAt)

end Continuance.ReciprocalRadiation
