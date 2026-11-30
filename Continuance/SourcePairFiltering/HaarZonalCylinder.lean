import Continuance.SourcePairFiltering.HaarZonalCartesian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Vertical line and Euclidean plane for the Haar cap

The physical three-dimensional volume is transported to a product of a
vertical real line and an ordinary two-dimensional Euclidean plane. This
form lets Mathlib's exact disk-volume theorem evaluate horizontal slices.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)
private abbrev EuclideanTwo := EuclideanSpace ℝ (Fin 2)

/-- Cartesian vertical-horizontal coordinates with a genuine Euclidean
norm on the horizontal plane. -/
noncomputable def euclideanThreeCylinderEquiv :
    EuclideanThree ≃ᵐ ℝ × EuclideanTwo :=
  euclideanThreeVerticalEquiv.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

/-- This cylinder map preserves the actual three-dimensional volume. -/
theorem euclidean_three_cylinder_volume_preserving :
    MeasurePreserving euclideanThreeCylinderEquiv :=
  euclidean_three_vertical_volume_preserving.trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 2)))

/-- The first cylinder coordinate is the physical vertical coordinate. -/
theorem euclidean_three_cylinder_vertical (x : EuclideanThree) :
    (euclideanThreeCylinderEquiv x).1 = x 2 := by
  rfl

/-- The ordinary Euclidean norm decomposes into the vertical square and
the squared Euclidean norm of the horizontal plane. -/
theorem euclidean_three_cylinder_norm_sq (x : EuclideanThree) :
    ‖x‖ ^ 2 = (euclideanThreeCylinderEquiv x).1 ^ 2 +
      ‖(euclideanThreeCylinderEquiv x).2‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring
    _ = (euclideanThreeCylinderEquiv x).1 ^ 2 +
        ‖(euclideanThreeCylinderEquiv x).2‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2 =
        x 2 ^ 2 + (x 0 ^ 2 + x 1 ^ 2)
      ring

/-- The physical positive cap cone in vertical and Euclidean-plane
coordinates. -/
def positiveCylinderCap (t : ℝ) : Set (ℝ × EuclideanTwo) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧
    0 ≤ p.1 ∧ t ^ 2 * (p.1 ^ 2 + ‖p.2‖ ^ 2) ≤ p.1 ^ 2}

theorem positive_cylinder_cap_measurable (t : ℝ) :
    MeasurableSet (positiveCylinderCap t) := by
  unfold positiveCylinderCap
  measurability

/-- The unsquared physical cap condition is exactly the cylinder-set
membership condition, including the sign of vertical height. -/
theorem positive_cap_cone_cylinder_iff {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanThree) :
    x ∈ positiveCapCone t ↔
      euclideanThreeCylinderEquiv x ∈ positiveCylinderCap t := by
  change (‖x‖ < 1 ∧ t * ‖x‖ ≤ x 2) ↔
    ((euclideanThreeCylinderEquiv x).1 ^ 2 +
      ‖(euclideanThreeCylinderEquiv x).2‖ ^ 2 < 1 ∧
    0 ≤ (euclideanThreeCylinderEquiv x).1 ∧
    t ^ 2 * ((euclideanThreeCylinderEquiv x).1 ^ 2 +
      ‖(euclideanThreeCylinderEquiv x).2‖ ^ 2) ≤
      (euclideanThreeCylinderEquiv x).1 ^ 2)
  rw [← euclidean_three_cylinder_norm_sq,
    euclidean_three_cylinder_vertical]
  rw [sq_lt_one_iff₀ (norm_nonneg x)]
  simp only [euclidean_positive_cap_cone_iff ht x]

theorem positive_cap_cone_volume_eq_cylinder {t : ℝ} (ht : 0 ≤ t) :
    volume (positiveCapCone t) = volume (positiveCylinderCap t) := by
  have hpre : euclideanThreeCylinderEquiv ⁻¹' positiveCylinderCap t =
      positiveCapCone t := by
    ext x
    exact (positive_cap_cone_cylinder_iff ht x).symm
  rw [← hpre]
  exact euclidean_three_cylinder_volume_preserving.measure_preimage
    (positive_cylinder_cap_measurable t).nullMeasurableSet

/-- A horizontal slice is a disk centered at the origin, with two
competing squared-radius bounds. -/
def positiveCylinderSection (t z : ℝ) : Set EuclideanTwo :=
  {v | z ^ 2 + ‖v‖ ^ 2 < 1 ∧
    0 ≤ z ∧ t ^ 2 * (z ^ 2 + ‖v‖ ^ 2) ≤ z ^ 2}

/-- Tonelli reduces the physical cap-cone volume to actual Euclidean
two-dimensional disk-section volumes. -/
theorem positive_cap_cone_volume_cylinder_sections {t : ℝ} (ht : 0 ≤ t) :
    volume (positiveCapCone t) =
      ∫⁻ z : ℝ, volume (positiveCylinderSection t z) := by
  rw [positive_cap_cone_volume_eq_cylinder ht]
  change ((volume : Measure ℝ).prod (volume : Measure EuclideanTwo))
    (positiveCylinderCap t) = _
  rw [Measure.prod_apply (positive_cylinder_cap_measurable t)]
  rfl

/-- An open Euclidean disk described by its squared radius has exactly
`πc` two-dimensional Lebesgue volume. -/
theorem euclidean_two_open_disk_sq_volume {c : ℝ} (hc : 0 ≤ c) :
    volume {v : EuclideanTwo | ‖v‖ ^ 2 < c} =
      ENNReal.ofReal c * ENNReal.ofReal Real.pi := by
  have hset : {v : EuclideanTwo | ‖v‖ ^ 2 < c} =
      Metric.ball (0 : EuclideanTwo) (Real.sqrt c) := by
    ext v
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    change ‖v‖ ^ 2 < c ↔ ‖v‖ < Real.sqrt c
    calc
      ‖v‖ ^ 2 < c ↔ ‖v‖ ^ 2 < (Real.sqrt c) ^ 2 := by
        rw [Real.sq_sqrt hc]
      _ ↔ ‖v‖ < Real.sqrt c :=
        sq_lt_sq₀ (norm_nonneg v) (Real.sqrt_nonneg c)
  rw [hset, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]

/-- The closed version has the same volume: the boundary circle has zero
two-dimensional Lebesgue volume. -/
theorem euclidean_two_closed_disk_sq_volume {c : ℝ} (hc : 0 ≤ c) :
    volume {v : EuclideanTwo | ‖v‖ ^ 2 ≤ c} =
      ENNReal.ofReal c * ENNReal.ofReal Real.pi := by
  have hset : {v : EuclideanTwo | ‖v‖ ^ 2 ≤ c} =
      Metric.closedBall (0 : EuclideanTwo) (Real.sqrt c) := by
    ext v
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    change ‖v‖ ^ 2 ≤ c ↔ ‖v‖ ≤ Real.sqrt c
    calc
      ‖v‖ ^ 2 ≤ c ↔ ‖v‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by
        rw [Real.sq_sqrt hc]
      _ ↔ ‖v‖ ≤ Real.sqrt c :=
        sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg c)
  rw [hset, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc]

/-- Below the crossover height, the cone inequality determines a closed
Euclidean disk, and the unit-ball inequality is then automatic. -/
theorem positive_cylinder_section_lower_volume {t z : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hz : 0 < z) (hzt : z < t) :
    volume (positiveCylinderSection t z) =
      ENNReal.ofReal (z ^ 2 * (1 - t ^ 2) / t ^ 2) *
        ENNReal.ofReal Real.pi := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht2one : t ^ 2 < 1 := (sq_lt_one_iff₀ ht.le).2 ht1
  have hz2t2 : z ^ 2 < t ^ 2 := (sq_lt_sq₀ hz.le ht.le).2 hzt
  have hc : 0 ≤ z ^ 2 * (1 - t ^ 2) / t ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg z) (sub_nonneg.mpr ht2one.le)) ht2.le
  have hstrict : z ^ 2 * (1 - t ^ 2) / t ^ 2 < 1 - z ^ 2 := by
    apply (div_lt_iff₀ ht2).2
    nlinarith
  have hset : positiveCylinderSection t z =
      {v : EuclideanTwo | ‖v‖ ^ 2 ≤ z ^ 2 * (1 - t ^ 2) / t ^ 2} := by
    ext v
    change (z ^ 2 + ‖v‖ ^ 2 < 1 ∧ 0 ≤ z ∧
      t ^ 2 * (z ^ 2 + ‖v‖ ^ 2) ≤ z ^ 2) ↔
        ‖v‖ ^ 2 ≤ z ^ 2 * (1 - t ^ 2) / t ^ 2
    rw [cap_section_cone_iff ht]
    constructor
    · exact fun h => h.2.2
    · intro h
      exact ⟨by linarith, hz.le, h⟩
  rw [hset, euclidean_two_closed_disk_sq_volume hc]

/-- At and above the crossover height, the unit ball determines an open
Euclidean disk, and the cap cone inequality is automatic. -/
theorem positive_cylinder_section_upper_volume {t z : ℝ}
    (ht : 0 < t) (htz : t ≤ z) (hz1 : z < 1) :
    volume (positiveCylinderSection t z) =
      ENNReal.ofReal (1 - z ^ 2) * ENNReal.ofReal Real.pi := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hz : 0 ≤ z := ht.le.trans htz
  have hz2one : z ^ 2 < 1 := (sq_lt_one_iff₀ hz).2 hz1
  have hc : 0 ≤ 1 - z ^ 2 := sub_nonneg.mpr hz2one.le
  have ht2z2 : t ^ 2 ≤ z ^ 2 := (sq_le_sq₀ ht.le hz).2 htz
  have hcompare : 1 - z ^ 2 ≤ z ^ 2 * (1 - t ^ 2) / t ^ 2 := by
    apply (le_div_iff₀ ht2).2
    nlinarith
  have hset : positiveCylinderSection t z =
      {v : EuclideanTwo | ‖v‖ ^ 2 < 1 - z ^ 2} := by
    ext v
    change (z ^ 2 + ‖v‖ ^ 2 < 1 ∧ 0 ≤ z ∧
      t ^ 2 * (z ^ 2 + ‖v‖ ^ 2) ≤ z ^ 2) ↔
        ‖v‖ ^ 2 < 1 - z ^ 2
    rw [cap_section_cone_iff ht]
    constructor
    · exact fun h => by linarith [h.1]
    · intro h
      exact ⟨by linarith, hz, h.le.trans hcompare⟩
  rw [hset, euclidean_two_open_disk_sq_volume hc]

/-- Below the equatorial plane the positive cap has no horizontal slice. -/
theorem positive_cylinder_section_empty_below {t z : ℝ} (hz : z < 0) :
    positiveCylinderSection t z = ∅ := by
  ext v
  simp only [positiveCylinderSection, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  linarith [h.2.1]

/-- The open unit ball has no slice at or above unit height. -/
theorem positive_cylinder_section_empty_above {t z : ℝ} (hz : 1 ≤ z) :
    positiveCylinderSection t z = ∅ := by
  have hz2 : 1 ≤ z ^ 2 := by
    simpa using
      (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith)).2 hz
  ext v
  simp only [positiveCylinderSection, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  nlinarith [sq_nonneg (‖v‖)]

/-- The equatorial-height slice of a strictly positive cap is at most
one point, so it has zero plane volume. -/
theorem positive_cylinder_section_zero_volume {t : ℝ} (ht : 0 < t) :
    volume (positiveCylinderSection t 0) = 0 := by
  have hsubset : positiveCylinderSection t 0 ⊆ {(0 : EuclideanTwo)} := by
    intro v hv
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hprod : t ^ 2 * ‖v‖ ^ 2 = 0 := by
      have hle : t ^ 2 * ‖v‖ ^ 2 ≤ 0 := by
        simpa [positiveCylinderSection] using hv.2.2
      exact le_antisymm hle (mul_nonneg ht2.le (sq_nonneg _))
    have hnormsq : ‖v‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left ht2.ne'
    have hnorm : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    simpa using (norm_eq_zero.mp hnorm)
  exact le_antisymm ((measure_mono hsubset).trans (by simp)) bot_le

/-- The real disk-area profile whose Lebesgue integral remains to be
identified with the cap-cone volume. -/
noncomputable def positiveCapSectionProfile (t z : ℝ) : ℝ :=
  if 0 < z ∧ z < t then z ^ 2 * (1 - t ^ 2) / t ^ 2
  else if t ≤ z ∧ z < 1 then 1 - z ^ 2
  else 0

/-- Every actual horizontal slice has exactly the checked disk-area
profile, including the zero-height and exterior cases. -/
theorem positive_cylinder_section_volume_profile {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (z : ℝ) :
    volume (positiveCylinderSection t z) =
      ENNReal.ofReal (positiveCapSectionProfile t z) *
        ENNReal.ofReal Real.pi := by
  by_cases hz0 : z < 0
  · rw [positive_cylinder_section_empty_below hz0]
    simp [positiveCapSectionProfile, not_lt.mpr hz0.le,
      not_le.mpr (lt_trans hz0 ht)]
  by_cases hz : z = 0
  · subst z
    rw [positive_cylinder_section_zero_volume ht]
    simp [positiveCapSectionProfile, not_le.mpr ht]
  have hzpos : 0 < z := lt_of_le_of_ne (le_of_not_gt hz0) (Ne.symm hz)
  by_cases hzt : z < t
  · rw [positive_cylinder_section_lower_volume ht ht1 hzpos hzt]
    simp [positiveCapSectionProfile, hzpos, hzt]
  have htz : t ≤ z := le_of_not_gt hzt
  by_cases hz1 : z < 1
  · rw [positive_cylinder_section_upper_volume ht htz hz1]
    simp [positiveCapSectionProfile, hzt, htz, hz1]
  · rw [positive_cylinder_section_empty_above (le_of_not_gt hz1)]
    simp [positiveCapSectionProfile, hzt, hz1]

theorem positive_cap_section_profile_measurable (t : ℝ) :
    Measurable (positiveCapSectionProfile t) := by
  unfold positiveCapSectionProfile
  have hlow : MeasurableSet {z : ℝ | 0 < z ∧ z < t} := by
    change MeasurableSet (Set.Ioo 0 t)
    exact measurableSet_Ioo
  have hupper : MeasurableSet {z : ℝ | t ≤ z ∧ z < 1} := by
    change MeasurableSet (Set.Ico t 1)
    exact measurableSet_Ico
  exact Measurable.ite hlow (by fun_prop)
    (Measurable.ite hupper (by fun_prop) measurable_const)

/-- The actual three-dimensional cap-cone volume is the Lebesgue
integral of the fully evaluated disk profile times `π`. The remaining
operation is to compute this one-dimensional integral. -/
theorem positive_cap_cone_volume_profile {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    volume (positiveCapCone t) =
      (∫⁻ z : ℝ, ENNReal.ofReal (positiveCapSectionProfile t z)) *
        ENNReal.ofReal Real.pi := by
  rw [positive_cap_cone_volume_cylinder_sections ht.le]
  simp_rw [positive_cylinder_section_volume_profile ht ht1]
  exact lintegral_mul_const _
    ((positive_cap_section_profile_measurable t).ennreal_ofReal)

/-- The piecewise disk-area profile is the sum of two disjoint interval
indicators, so its whole-line integral can be reduced to two ordinary
interval integrals. -/
theorem positive_cap_section_profile_indicator (t z : ℝ) :
    positiveCapSectionProfile t z =
      (Set.Ioo (0 : ℝ) t).indicator
        (fun u : ℝ => u ^ 2 * ((1 - t ^ 2) / t ^ 2)) z +
      (Set.Ico t 1).indicator (fun u : ℝ => 1 - u ^ 2) z := by
  simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ico]
  by_cases hlow : 0 < z ∧ z < t
  · have hnotupper : ¬(t ≤ z ∧ z < 1) := by
      intro h
      exact not_lt_of_ge h.1 hlow.2
    simp [positiveCapSectionProfile, hlow, hnotupper]
    ring
  · by_cases hupper : t ≤ z ∧ z < 1
    · simp [positiveCapSectionProfile, hlow, hupper]
    · simp [positiveCapSectionProfile, hlow, hupper]

/-- The compactly supported polynomial disk-area profile is genuinely
Lebesgue integrable, so its nonnegative integral is not an undefined
Bochner integral convention. -/
theorem positive_cap_section_profile_integrable {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    Integrable (positiveCapSectionProfile t) volume := by
  have hlow : IntegrableOn
      (fun z : ℝ => z ^ 2 * ((1 - t ^ 2) / t ^ 2)) (Set.Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
      ((by fun_prop : Continuous (fun z : ℝ =>
        z ^ 2 * ((1 - t ^ 2) / t ^ 2))).intervalIntegrable 0 t)
  have hupper : IntegrableOn
      (fun z : ℝ => 1 - z ^ 2) (Set.Ico t 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht1.le).1
      ((by fun_prop : Continuous (fun z : ℝ => 1 - z ^ 2)).intervalIntegrable t 1)
  have hsum := (hlow.integrable_indicator measurableSet_Ioo).add
    (hupper.integrable_indicator measurableSet_Ico)
  convert hsum using 1
  funext z
  exact positive_cap_section_profile_indicator t z

/-- The physical cone's area profile has the one-variable integral
already checked by the explicit cap-section antiderivative. -/
theorem positive_cap_section_profile_integral {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (∫ z : ℝ, positiveCapSectionProfile t z) =
      (2 / 3 : ℝ) * (1 - t) := by
  have hlow : IntegrableOn
      (fun z : ℝ => z ^ 2 * ((1 - t ^ 2) / t ^ 2)) (Set.Ioo 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).1
      ((by fun_prop : Continuous (fun z : ℝ =>
        z ^ 2 * ((1 - t ^ 2) / t ^ 2))).intervalIntegrable 0 t)
  have hupper : IntegrableOn
      (fun z : ℝ => 1 - z ^ 2) (Set.Ico t 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht1.le).1
      ((by fun_prop : Continuous (fun z : ℝ => 1 - z ^ 2)).intervalIntegrable t 1)
  calc
    (∫ z : ℝ, positiveCapSectionProfile t z) =
        ∫ z : ℝ,
          (Set.Ioo (0 : ℝ) t).indicator
            (fun u : ℝ => u ^ 2 * ((1 - t ^ 2) / t ^ 2)) z +
          (Set.Ico t 1).indicator (fun u : ℝ => 1 - u ^ 2) z := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall
              (fun z => positive_cap_section_profile_indicator t z)
    _ = (∫ z : ℝ, (Set.Ioo (0 : ℝ) t).indicator
          (fun u : ℝ => u ^ 2 * ((1 - t ^ 2) / t ^ 2)) z) +
        (∫ z : ℝ, (Set.Ico t 1).indicator
          (fun u : ℝ => 1 - u ^ 2) z) :=
            integral_add (hlow.integrable_indicator measurableSet_Ioo)
              (hupper.integrable_indicator measurableSet_Ico)
    _ = (∫ z in Set.Ioo (0 : ℝ) t,
          z ^ 2 * ((1 - t ^ 2) / t ^ 2)) +
        (∫ z in Set.Ico t 1, (1 : ℝ) - z ^ 2) := by
          rw [integral_indicator measurableSet_Ioo,
            integral_indicator measurableSet_Ico]
    _ = (2 / 3 : ℝ) * (1 - t) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le,
        integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht1.le]
      exact unit_ball_cap_section_integral ht ht1

/-- Every disk area in the checked piecewise profile is nonnegative. -/
theorem positive_cap_section_profile_nonneg {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (z : ℝ) :
    0 ≤ positiveCapSectionProfile t z := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht2one : t ^ 2 < 1 := (sq_lt_one_iff₀ ht.le).2 ht1
  by_cases hlow : 0 < z ∧ z < t
  · simpa [positiveCapSectionProfile, hlow] using
      (div_nonneg (mul_nonneg (sq_nonneg z)
        (sub_nonneg.mpr ht2one.le)) ht2.le)
  by_cases hupper : t ≤ z ∧ z < 1
  · have hz : 0 ≤ z := ht.le.trans hupper.1
    have hzsq : z ^ 2 < 1 := (sq_lt_one_iff₀ hz).2 hupper.2
    simpa [positiveCapSectionProfile, hlow, hupper] using
      (sub_nonneg.mpr hzsq.le)
  · simp [positiveCapSectionProfile, hlow, hupper]

/-- The actual positive-cap cone has exactly the computed
three-dimensional Lebesgue volume. The right side is kept as a product
of nonnegative real embeddings for direct use with `toSphere_apply'`. -/
theorem positive_cap_cone_exact_volume {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    volume (positiveCapCone t) =
      ENNReal.ofReal ((2 / 3 : ℝ) * (1 - t)) *
        ENNReal.ofReal Real.pi := by
  have hlin := ofReal_integral_eq_lintegral_ofReal
    (positive_cap_section_profile_integrable ht ht1)
    (Filter.Eventually.of_forall
      (positive_cap_section_profile_nonneg ht ht1))
  rw [positive_cap_cone_volume_profile ht ht1, ← hlin,
    positive_cap_section_profile_integral ht ht1]

/-- Human-readable physical volume of the positive-threshold cone
inside the open unit ball. -/
theorem positive_cap_cone_exact_volume_real {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (volume (positiveCapCone t)).toReal =
      (2 * Real.pi / 3) * (1 - t) := by
  rw [positive_cap_cone_exact_volume ht ht1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity :
      0 ≤ (2 / 3 : ℝ) * (1 - t)),
    ENNReal.toReal_ofReal Real.pi_nonneg]
  ring
end Continuance.SourcePairFiltering
