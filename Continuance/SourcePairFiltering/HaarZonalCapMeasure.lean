import Continuance.SourcePairFiltering.HaarZonalCylinder
import Continuance.SourcePairFiltering.EuclideanAngularDistance
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic

/-!
# From the physical cone to Mathlib's sphere-cap measure

The exact cone volume has been computed. This module identifies the cone,
apart from its null origin, with Mathlib's radial image of a unit-sphere cap.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory Metric
open scoped Pointwise ENNReal

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)
private abbrev EuclideanTwo := EuclideanSpace ℝ (Fin 2)

/-- A closed vertical cap on the physical unit sphere. -/
def positiveSphereCap (t : ℝ) : Set (sphere (0 : EuclideanThree) 1) :=
  {n | t ≤ n.1 2}

/-- The opposite closed cap and its open-unit-ball radial cone. -/
def lowerSphereCap (t : ℝ) : Set (sphere (0 : EuclideanThree) 1) :=
  {n | n.1 2 ≤ t}

def lowerCapCone (t : ℝ) : Set EuclideanThree :=
  {x | ‖x‖ < 1 ∧ x 2 ≤ t * ‖x‖}

theorem positive_sphere_cap_measurable (t : ℝ) :
    MeasurableSet (positiveSphereCap t) := by
  unfold positiveSphereCap
  measurability

theorem lower_sphere_cap_measurable (t : ℝ) :
    MeasurableSet (lowerSphereCap t) := by
  unfold lowerSphereCap
  measurability

/-- Every point on the physical unit sphere has vertical coordinate in `[-1,1]`. -/
theorem sphere_vertical_abs_le_one
    (n : sphere (0 : EuclideanThree) 1) : |n.1 2| ≤ 1 := by
  have hn : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
  have h := abs_real_inner_le_norm verticalAxis n.1
  simpa [vertical_axis_inner, vertical_axis_unit, hn] using h

/-- Reflection across the horizontal plane, as a volume-preserving isometry. -/
noncomputable def verticalReflection : EuclideanThree ≃ₗᵢ[ℝ] EuclideanThree :=
  (ℝ ∙ verticalAxis)ᗮ.reflection

theorem vertical_reflection_axis :
    verticalReflection verticalAxis = -verticalAxis := by
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg verticalAxis

theorem vertical_reflection_coordinate (x : EuclideanThree) :
    (verticalReflection x) 2 = -(x 2) := by
  have h := verticalReflection.inner_map_map verticalAxis x
  rw [vertical_reflection_axis, inner_neg_left,
    vertical_axis_inner, vertical_axis_inner] at h
  linarith

theorem lower_cap_cone_reflection_preimage (t : ℝ) :
    verticalReflection ⁻¹' positiveCapCone (-t) = lowerCapCone t := by
  ext x
  change (‖verticalReflection x‖ < 1 ∧
      (-t) * ‖verticalReflection x‖ ≤ (verticalReflection x) 2) ↔
    (‖x‖ < 1 ∧ x 2 ≤ t * ‖x‖)
  rw [verticalReflection.norm_map, vertical_reflection_coordinate]
  constructor <;> rintro ⟨hball, hcap⟩ <;> constructor
  · exact hball
  · linarith
  · exact hball
  · linarith

theorem positive_sphere_cap_empty {t : ℝ} (ht : 1 < t) :
    positiveSphereCap t = ∅ := by
  ext n
  constructor
  · intro hn
    have hbound := (abs_le.mp (sphere_vertical_abs_le_one n)).2
    exact False.elim ((not_le_of_gt ht) ((show t ≤ n.1 2 from hn).trans hbound))
  · intro hn
    exact hn.elim

theorem positive_sphere_cap_univ {t : ℝ} (ht : t ≤ -1) :
    positiveSphereCap t = Set.univ := by
  ext n
  constructor
  · intro _
    trivial
  · intro _
    exact ht.trans (abs_le.mp (sphere_vertical_abs_le_one n)).1

/-- Caps above the north pole are empty. -/
theorem positive_sphere_cap_measure_above_one {t : ℝ} (ht : 1 < t) :
    (volume : Measure EuclideanThree).toSphere (positiveSphereCap t) = 0 := by
  rw [positive_sphere_cap_empty ht, measure_empty]

/-- Caps at or below the south pole have the full `4π` area. -/
theorem positive_sphere_cap_measure_below_neg_one {t : ℝ} (ht : t ≤ -1) :
    (volume : Measure EuclideanThree).toSphere.real (positiveSphereCap t) =
      4 * Real.pi := by
  rw [positive_sphere_cap_univ ht, euclidean_three_toSphere_total]

/-- Mathlib's open-radius image of the cap is exactly the physical
unit-ball cone with its origin removed. -/
theorem positive_sphere_cap_radial_image (t : ℝ) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' positiveSphereCap t) =
      positiveCapCone t \ {(0 : EuclideanThree)} := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, rfl⟩
    have hnNorm : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    have hrNorm : ‖r • n.1‖ = r := by
      simp [norm_smul, abs_of_pos hr.1, hnNorm]
    have hxpos : 0 < ‖r • n.1‖ := by rw [hrNorm]; exact hr.1
    constructor
    · change ‖r • n.1‖ < 1 ∧ t * ‖r • n.1‖ ≤ (r • n.1) 2
      constructor
      · rw [hrNorm]; exact hr.2
      · rw [hrNorm]
        change t * r ≤ r * n.1 2
        have hn' : t ≤ n.1 2 := hn
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hn' hr.1.le
    · exact (norm_pos_iff.mp hxpos)
  · intro hx
    have hcone : ‖x‖ < 1 ∧ t * ‖x‖ ≤ x 2 := hx.1
    have hxne : x ≠ 0 := hx.2
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    let n : sphere (0 : EuclideanThree) 1 :=
      ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        simp [inv_mul_cancel₀ hr.ne']⟩
    have hncap : n ∈ positiveSphereCap t := by
      change t ≤ (‖x‖⁻¹ • x) 2
      change t ≤ ‖x‖⁻¹ * x 2
      convert (le_div_iff₀ hr).2 hcone.2 using 1 <;> ring
    refine ⟨‖x‖, ⟨hr, hcone.1⟩, n.1, ⟨n, hncap, rfl⟩, ?_⟩
    exact smul_inv_smul₀ hr.ne' x

/-- The lower cap has the corresponding reflected radial cone. -/
theorem lower_sphere_cap_radial_image (t : ℝ) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' lowerSphereCap t) =
      lowerCapCone t \ {(0 : EuclideanThree)} := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, rfl⟩
    have hnNorm : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    have hrNorm : ‖r • n.1‖ = r := by
      simp [norm_smul, abs_of_pos hr.1, hnNorm]
    have hxpos : 0 < ‖r • n.1‖ := by rw [hrNorm]; exact hr.1
    constructor
    · change ‖r • n.1‖ < 1 ∧ (r • n.1) 2 ≤ t * ‖r • n.1‖
      constructor
      · rw [hrNorm]; exact hr.2
      · rw [hrNorm]
        change r * n.1 2 ≤ t * r
        have hn' : n.1 2 ≤ t := hn
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hn' hr.1.le
    · exact norm_pos_iff.mp hxpos
  · intro hx
    have hcone : ‖x‖ < 1 ∧ x 2 ≤ t * ‖x‖ := hx.1
    have hxne : x ≠ 0 := hx.2
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    let n : sphere (0 : EuclideanThree) 1 :=
      ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        simp [inv_mul_cancel₀ hr.ne']⟩
    have hncap : n ∈ lowerSphereCap t := by
      change (‖x‖⁻¹ • x) 2 ≤ t
      change ‖x‖⁻¹ * x 2 ≤ t
      convert (div_le_iff₀ hr).2 hcone.2 using 1 <;> ring
    refine ⟨‖x‖, ⟨hr, hcone.1⟩, n.1, ⟨n, hncap, rfl⟩, ?_⟩
    exact smul_inv_smul₀ hr.ne' x

/-- Vertical reflection identifies the Haar areas of opposite closed caps. -/
theorem lower_sphere_cap_measure_eq_positive (t : ℝ) :
    (volume : Measure EuclideanThree).toSphere (lowerSphereCap t) =
      (volume : Measure EuclideanThree).toSphere (positiveSphereCap (-t)) := by
  rw [(volume : Measure EuclideanThree).toSphere_apply'
      (lower_sphere_cap_measurable t),
    (volume : Measure EuclideanThree).toSphere_apply'
      (positive_sphere_cap_measurable (-t)),
    lower_sphere_cap_radial_image, positive_sphere_cap_radial_image,
    measure_sdiff_null (measure_singleton (0 : EuclideanThree)),
    measure_sdiff_null (measure_singleton (0 : EuclideanThree))]
  have hmeas : MeasurableSet (positiveCapCone (-t)) := by
    change MeasurableSet {x : EuclideanThree |
      ‖x‖ < 1 ∧ (-t) * ‖x‖ ≤ x 2}
    measurability
  rw [← lower_cap_cone_reflection_preimage t]
  rw [verticalReflection.measurePreserving.measure_preimage hmeas.nullMeasurableSet]

/-- Exact area of a positive-height cap for Mathlib's physical sphere measure. -/
theorem positive_sphere_cap_exact_measure {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (volume : Measure EuclideanThree).toSphere (positiveSphereCap t) =
      ENNReal.ofReal (2 * Real.pi * (1 - t)) := by
  rw [(volume : Measure EuclideanThree).toSphere_apply'
      (positive_sphere_cap_measurable t),
    positive_sphere_cap_radial_image,
    measure_sdiff_null (measure_singleton (0 : EuclideanThree)),
    positive_cap_cone_exact_volume ht ht1]
  have hnum : (3 : ENNReal) * ENNReal.ofReal (2 / 3 : ℝ) = 2 := by
    calc
      (3 : ENNReal) * ENNReal.ofReal (2 / 3 : ℝ) =
          ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal (2 / 3 : ℝ) := by norm_num
      _ = ENNReal.ofReal ((3 : ℝ) * (2 / 3)) :=
        (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)).symm
      _ = 2 := by norm_num
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  conv_rhs =>
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) * Real.pi),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    (3 : ENNReal) * (ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal (1 - t) *
      ENNReal.ofReal Real.pi) =
        (3 * ENNReal.ofReal (2 / 3 : ℝ)) * ENNReal.ofReal Real.pi *
          ENNReal.ofReal (1 - t) := by ac_rfl
    _ = 2 * ENNReal.ofReal Real.pi * ENNReal.ofReal (1 - t) := by rw [hnum]

/-- The real-valued form of the exact positive-cap area. -/
theorem positive_sphere_cap_exact_measure_real {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (volume : Measure EuclideanThree).toSphere.real (positiveSphereCap t) =
      2 * Real.pi * (1 - t) := by
  rw [Measure.real, positive_sphere_cap_exact_measure ht ht1,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (1 - t))]

/-- A fixed positive latitude carries no Haar-sphere area. -/
def sphereLatitude (t : ℝ) : Set (sphere (0 : EuclideanThree) 1) :=
  {n | n.1 2 = t}

theorem sphere_latitude_measurable (t : ℝ) :
    MeasurableSet (sphereLatitude t) := by
  unfold sphereLatitude
  measurability

def latitudeCone (t : ℝ) : Set EuclideanThree :=
  {x | ‖x‖ < 1 ∧ x 2 = t * ‖x‖}

theorem latitude_cone_reflection_preimage (t : ℝ) :
    verticalReflection ⁻¹' latitudeCone (-t) = latitudeCone t := by
  ext x
  change (‖verticalReflection x‖ < 1 ∧
      (verticalReflection x) 2 = (-t) * ‖verticalReflection x‖) ↔
    (‖x‖ < 1 ∧ x 2 = t * ‖x‖)
  rw [verticalReflection.norm_map, vertical_reflection_coordinate]
  constructor <;> rintro ⟨hball, hlat⟩ <;> constructor
  · exact hball
  · linarith
  · exact hball
  · linarith

theorem sphere_latitude_radial_image (t : ℝ) :
    Set.Ioo (0 : ℝ) 1 • ((↑) '' sphereLatitude t) =
      latitudeCone t \ {(0 : EuclideanThree)} := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨n, hn, rfl⟩, rfl⟩
    have hnNorm : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    have hrNorm : ‖r • n.1‖ = r := by
      simp [norm_smul, abs_of_pos hr.1, hnNorm]
    have hxpos : 0 < ‖r • n.1‖ := by rw [hrNorm]; exact hr.1
    constructor
    · change ‖r • n.1‖ < 1 ∧ (r • n.1) 2 = t * ‖r • n.1‖
      constructor
      · rw [hrNorm]; exact hr.2
      · rw [hrNorm]
        change r * n.1 2 = t * r
        have hn' : n.1 2 = t := hn
        rw [hn']; ring
    · exact norm_pos_iff.mp hxpos
  · intro hx
    have hcone : ‖x‖ < 1 ∧ x 2 = t * ‖x‖ := hx.1
    have hxne : x ≠ 0 := hx.2
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    let n : sphere (0 : EuclideanThree) 1 :=
      ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        simp [inv_mul_cancel₀ hr.ne']⟩
    have hnlat : n ∈ sphereLatitude t := by
      change (‖x‖⁻¹ • x) 2 = t
      change ‖x‖⁻¹ * x 2 = t
      rw [hcone.2]
      field_simp
    refine ⟨‖x‖, ⟨hr, hcone.1⟩, n.1, ⟨n, hnlat, rfl⟩, ?_⟩
    exact smul_inv_smul₀ hr.ne' x

theorem sphere_latitude_measure_reflection (t : ℝ) :
    (volume : Measure EuclideanThree).toSphere (sphereLatitude t) =
      (volume : Measure EuclideanThree).toSphere (sphereLatitude (-t)) := by
  rw [(volume : Measure EuclideanThree).toSphere_apply'
      (sphere_latitude_measurable t),
    (volume : Measure EuclideanThree).toSphere_apply'
      (sphere_latitude_measurable (-t)),
    sphere_latitude_radial_image, sphere_latitude_radial_image,
    measure_sdiff_null (measure_singleton (0 : EuclideanThree)),
    measure_sdiff_null (measure_singleton (0 : EuclideanThree))]
  have hmeas : MeasurableSet (latitudeCone (-t)) := by
    change MeasurableSet {x : EuclideanThree |
      ‖x‖ < 1 ∧ x 2 = (-t) * ‖x‖}
    measurability
  rw [← latitude_cone_reflection_preimage t]
  rw [verticalReflection.measurePreserving.measure_preimage hmeas.nullMeasurableSet]

theorem positive_sphere_latitude_null {t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) :
    (volume : Measure EuclideanThree).toSphere (sphereLatitude t) = 0 := by
  let μ : Measure (sphere (0 : EuclideanThree) 1) :=
    (volume : Measure EuclideanThree).toSphere
  have hsubset : sphereLatitude t ⊆ positiveSphereCap t := by
    intro n hn
    change n.1 2 = t at hn
    change t ≤ n.1 2
    exact hn.symm.le
  have hcapfin : μ (positiveSphereCap t) ≠ ∞ := by
    rw [positive_sphere_cap_exact_measure ht ht1]
    exact ENNReal.ofReal_ne_top
  have hlatfin : μ (sphereLatitude t) ≠ ∞ :=
    measure_ne_top_of_subset hsubset hcapfin
  apply (measureReal_eq_zero_iff hlatfin).mp
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := min ((1 - t) / 2) (ε / (4 * Real.pi))
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
    have hδleft : δ ≤ (1 - t) / 2 := min_le_left _ _
    have hδright : δ ≤ ε / (4 * Real.pi) := min_le_right _ _
    have hu : 0 < t + δ := by linarith
    have hu1 : t + δ < 1 := by linarith
    have hsub : sphereLatitude t ⊆
        positiveSphereCap t \ positiveSphereCap (t + δ) := by
      intro n hn
      have hn' : n.1 2 = t := hn
      constructor
      · exact hn'.symm.le
      · intro hcap
        have hcap' : t + δ ≤ n.1 2 := hcap
        linarith
    have hcapmono : positiveSphereCap (t + δ) ⊆ positiveSphereCap t := by
      intro n hn
      have hn' : t + δ ≤ n.1 2 := hn
      exact (le_add_of_nonneg_right hδpos.le).trans hn'
    have hbound := measureReal_mono (μ := μ) hsub
      (by exact measure_ne_top_of_subset (Set.diff_subset) hcapfin)
    rw [measureReal_sdiff hcapmono
      (positive_sphere_cap_measurable (t + δ)) hcapfin,
      positive_sphere_cap_exact_measure_real ht ht1,
      positive_sphere_cap_exact_measure_real hu hu1] at hbound
    have hδsmall : 2 * Real.pi * δ ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδright
        (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      have hcalc : (2 * Real.pi) * (ε / (4 * Real.pi)) = ε / 2 := by
        field_simp
        ring
      nlinarith
    change μ.real (sphereLatitude t) ≤ 0 + ε
    nlinarith [hbound, hδsmall]
  · exact measureReal_nonneg

/-- The equator is null because its radial image lies in a Lebesgue-null
coordinate plane. -/
theorem sphere_equator_null :
    (volume : Measure EuclideanThree).toSphere (sphereLatitude 0) = 0 := by
  have hplane : (volume : Measure EuclideanThree)
      {x : EuclideanThree | x 2 = 0} = 0 := by
    have hset : {x : EuclideanThree | x 2 = 0} =
        euclideanThreeCylinderEquiv ⁻¹'
          ({0} ×ˢ (Set.univ : Set EuclideanTwo)) := by
      ext x
      simp [euclidean_three_cylinder_vertical]
    rw [hset, euclidean_three_cylinder_volume_preserving.measure_preimage
      (((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet)]
    change ((volume : Measure ℝ).prod (volume : Measure EuclideanTwo))
      ({0} ×ˢ Set.univ) = 0
    rw [Measure.prod_prod]
    simp
  rw [(volume : Measure EuclideanThree).toSphere_apply'
      (sphere_latitude_measurable 0), sphere_latitude_radial_image]
  have hsub : latitudeCone 0 \ {(0 : EuclideanThree)} ⊆
      {x : EuclideanThree | x 2 = 0} := by
    intro x hx
    have hcone : x ∈ latitudeCone 0 := hx.1
    change ‖x‖ < 1 ∧ x 2 = (0 : ℝ) * ‖x‖ at hcone
    simpa using hcone.2
  rw [measure_mono_null hsub hplane, mul_zero]

/-- Every latitude strictly below the equator also has zero area. -/
theorem negative_sphere_latitude_null {t : ℝ}
    (ht : -1 < t) (ht0 : t < 0) :
    (volume : Measure EuclideanThree).toSphere (sphereLatitude t) = 0 := by
  rw [sphere_latitude_measure_reflection t]
  exact positive_sphere_latitude_null (by linarith) (by linarith)

/-- The reflected positive-cap formula determines every interior negative cap. -/
theorem negative_sphere_cap_exact_measure_real {t : ℝ}
    (ht : -1 < t) (ht0 : t < 0) :
    (volume : Measure EuclideanThree).toSphere.real (positiveSphereCap t) =
      2 * Real.pi * (1 - t) := by
  let μ : Measure (sphere (0 : EuclideanThree) 1) :=
    (volume : Measure EuclideanThree).toSphere
  have hunion : positiveSphereCap t ∪ lowerSphereCap t = Set.univ := by
    ext n
    constructor
    · intro _
      trivial
    · intro _
      rcases le_total t (n.1 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hinter : positiveSphereCap t ∩ lowerSphereCap t = sphereLatitude t := by
    ext n
    constructor
    · rintro ⟨hupper, hlower⟩
      exact le_antisymm hlower hupper
    · intro h
      have hn : n.1 2 = t := h
      exact ⟨hn.symm.le, hn.le⟩
  have hcapfin : μ (positiveSphereCap t) ≠ ∞ := by finiteness
  have hlowfin : μ (lowerSphereCap t) ≠ ∞ := by finiteness
  have hsum := measureReal_union_add_inter
    (s := positiveSphereCap t) (t := lowerSphereCap t)
    (lower_sphere_cap_measurable t) hcapfin hlowfin
  rw [hunion, hinter] at hsum
  have hlat : μ.real (sphereLatitude t) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact negative_sphere_latitude_null ht ht0
  have hlow : μ.real (lowerSphereCap t) = 2 * Real.pi * (1 + t) := by
    change (μ (lowerSphereCap t)).toReal = _
    rw [lower_sphere_cap_measure_eq_positive t]
    simpa only [Measure.real, sub_neg_eq_add] using
      (positive_sphere_cap_exact_measure_real
        (t := -t) (by linarith) (by linarith))
  have htotal : μ.real Set.univ = 4 * Real.pi :=
    euclidean_three_toSphere_total
  rw [htotal, hlat, hlow] at hsum
  change μ.real (positiveSphereCap t) = _
  linarith

/-- The closed hemisphere has half the total sphere area. -/
theorem equatorial_sphere_cap_exact_measure_real :
    (volume : Measure EuclideanThree).toSphere.real (positiveSphereCap 0) =
      2 * Real.pi := by
  let μ : Measure (sphere (0 : EuclideanThree) 1) :=
    (volume : Measure EuclideanThree).toSphere
  have hunion : positiveSphereCap 0 ∪ lowerSphereCap 0 = Set.univ := by
    ext n
    constructor
    · intro _
      trivial
    · intro _
      rcases le_total (0 : ℝ) (n.1 2) with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hinter : positiveSphereCap 0 ∩ lowerSphereCap 0 = sphereLatitude 0 := by
    ext n
    constructor
    · rintro ⟨hupper, hlower⟩
      exact le_antisymm hlower hupper
    · intro h
      have hn : n.1 2 = 0 := h
      exact ⟨hn.symm.le, hn.le⟩
  have hcapfin : μ (positiveSphereCap 0) ≠ ∞ := by finiteness
  have hlowfin : μ (lowerSphereCap 0) ≠ ∞ := by finiteness
  have hsum := measureReal_union_add_inter
    (s := positiveSphereCap 0) (t := lowerSphereCap 0)
    (lower_sphere_cap_measurable 0) hcapfin hlowfin
  rw [hunion, hinter] at hsum
  have hlat : μ.real (sphereLatitude 0) = 0 := by
    rw [measureReal_eq_zero_iff]
    exact sphere_equator_null
  have hlow : μ.real (lowerSphereCap 0) =
      μ.real (positiveSphereCap 0) := by
    simpa [μ, Measure.real] using
      (congrArg ENNReal.toReal (lower_sphere_cap_measure_eq_positive 0))
  have htotal : μ.real Set.univ = 4 * Real.pi :=
    euclidean_three_toSphere_total
  rw [htotal, hlat, hlow] at hsum
  change μ.real (positiveSphereCap 0) = _
  linarith

/-- The north-pole boundary has zero Haar area. -/
theorem north_pole_sphere_cap_null :
    (volume : Measure EuclideanThree).toSphere (positiveSphereCap 1) = 0 := by
  let μ : Measure (sphere (0 : EuclideanThree) 1) :=
    (volume : Measure EuclideanThree).toSphere
  have hfin : μ (positiveSphereCap 1) ≠ ∞ := by finiteness
  apply (measureReal_eq_zero_iff hfin).mp
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (4 * Real.pi))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδleft : δ ≤ 1 / 2 := min_le_left _ _
    have hδright : δ ≤ ε / (4 * Real.pi) := min_le_right _ _
    have ht : 0 < 1 - δ := by linarith
    have ht1 : 1 - δ < 1 := by linarith
    have hsub : positiveSphereCap 1 ⊆ positiveSphereCap (1 - δ) := by
      intro n hn
      have hn' : (1 : ℝ) ≤ n.1 2 := hn
      exact (by linarith : 1 - δ ≤ 1).trans hn'
    have hbound := measureReal_mono (μ := μ) hsub
      (by rw [positive_sphere_cap_exact_measure ht ht1]; exact ENNReal.ofReal_ne_top)
    rw [positive_sphere_cap_exact_measure_real ht ht1] at hbound
    have hδsmall : 2 * Real.pi * δ ≤ ε / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hδright
        (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      have hcalc : (2 * Real.pi) * (ε / (4 * Real.pi)) = ε / 2 := by
        field_simp
        ring
      nlinarith
    change μ.real (positiveSphereCap 1) ≤ 0 + ε
    nlinarith [hbound, hδsmall]
  · exact measureReal_nonneg

/-- Complete closed-cap area law for every real vertical threshold. -/
theorem sphere_cap_measure_all_real (t : ℝ) :
    (volume : Measure EuclideanThree).toSphere.real (positiveSphereCap t) =
      if t ≤ -1 then 4 * Real.pi
      else if 1 ≤ t then 0
      else 2 * Real.pi * (1 - t) := by
  by_cases hlow : t ≤ -1
  · simp [hlow, positive_sphere_cap_measure_below_neg_one hlow]
  by_cases hhigh : 1 ≤ t
  · have hcap : (volume : Measure EuclideanThree).toSphere.real
        (positiveSphereCap t) = 0 := by
      rcases hhigh.eq_or_lt with rfl | hlt
      · simp [Measure.real, north_pole_sphere_cap_null]
      · simp [Measure.real, positive_sphere_cap_measure_above_one hlt]
    simp [hlow, hhigh, hcap]
  have hinsideLow : -1 < t := lt_of_not_ge hlow
  have hinsideHigh : t < 1 := lt_of_not_ge hhigh
  have hcap : (volume : Measure EuclideanThree).toSphere.real
      (positiveSphereCap t) = 2 * Real.pi * (1 - t) := by
    rcases lt_trichotomy t 0 with hneg | heq | hpos
    · exact negative_sphere_cap_exact_measure_real hinsideLow hneg
    · subst t
      simpa using equatorial_sphere_cap_exact_measure_real
    · exact positive_sphere_cap_exact_measure_real hpos hinsideHigh
  simp [hlow, hhigh, hcap]


end Continuance.SourcePairFiltering
