import Continuance.SourcePairFiltering.HaarZonalSections
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Cartesian coordinates for the Haar cap calculation

This module gives an exact volume-preserving split of physical Euclidean
three-space into its vertical real coordinate and two horizontal real
coordinates. It does not yet compute the measure of a spherical cap.
-/

namespace Continuance.SourcePairFiltering

open MeasureTheory

private abbrev EuclideanThree := EuclideanSpace ℝ (Fin 3)

/-- The physical vertical coordinate and the two remaining Cartesian
coordinates, as a measurable equivalence. -/
noncomputable def euclideanThreeVerticalEquiv :
    EuclideanThree ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))

/-- The Cartesian split preserves three-dimensional Lebesgue volume. -/
theorem euclidean_three_vertical_volume_preserving :
    MeasurePreserving euclideanThreeVerticalEquiv :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))

/-- The first coordinate of the split is exactly the paper's vertical
coordinate, without a rotation or a sign choice. -/
theorem euclidean_three_vertical_coordinate (x : EuclideanThree) :
    (euclideanThreeVerticalEquiv x).1 = x 2 := by
  rfl

/-- The horizontal pair consists of the two remaining source coordinates. -/
theorem euclidean_three_horizontal_coordinate (x : EuclideanThree) (j : Fin 2) :
    (euclideanThreeVerticalEquiv x).2 j = x ((Fin.last 2).succAbove j) := by
  rfl

/-- The Euclidean norm is the exact sum of the squared vertical and
horizontal coordinates used by the product-volume split. -/
theorem euclidean_three_vertical_norm_sq (x : EuclideanThree) :
    ‖x‖ ^ 2 = (euclideanThreeVerticalEquiv x).1 ^ 2 +
      (euclideanThreeVerticalEquiv x).2 0 ^ 2 +
      (euclideanThreeVerticalEquiv x).2 1 ^ 2 := by
  change ‖x‖ ^ 2 = x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The unsquared positive-threshold cone inequality is exactly its
squared form together with the sign of the vertical coordinate. -/
theorem euclidean_positive_cap_cone_iff {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanThree) :
    t * ‖x‖ ≤ x 2 ↔
      0 ≤ x 2 ∧ t ^ 2 * ‖x‖ ^ 2 ≤ (x 2) ^ 2 := by
  have hleft : 0 ≤ t * ‖x‖ := mul_nonneg ht (norm_nonneg x)
  constructor
  · intro h
    constructor
    · exact hleft.trans h
    · nlinarith [sq_le_sq₀ hleft (hleft.trans h) |>.2 h]
  · rintro ⟨hz, hsq⟩
    have hsq' : (t * ‖x‖) ^ 2 ≤ (x 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ hleft hz).1 hsq'

/-- A physical point belongs to the open unit-ball positive cap cone
exactly when its volume-preserving Cartesian coordinates satisfy the
corresponding three scalar inequalities. -/
theorem euclidean_positive_cap_cartesian_iff {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanThree) :
    (‖x‖ < 1 ∧ t * ‖x‖ ≤ x 2) ↔
      ((euclideanThreeVerticalEquiv x).1 ^ 2 +
          (euclideanThreeVerticalEquiv x).2 0 ^ 2 +
          (euclideanThreeVerticalEquiv x).2 1 ^ 2 < 1 ∧
        0 ≤ (euclideanThreeVerticalEquiv x).1 ∧
        t ^ 2 * ((euclideanThreeVerticalEquiv x).1 ^ 2 +
          (euclideanThreeVerticalEquiv x).2 0 ^ 2 +
          (euclideanThreeVerticalEquiv x).2 1 ^ 2) ≤
          (euclideanThreeVerticalEquiv x).1 ^ 2) := by
  rw [← euclidean_three_vertical_norm_sq,
    euclidean_three_vertical_coordinate]
  rw [sq_lt_one_iff₀ (norm_nonneg x)]
  simp only [euclidean_positive_cap_cone_iff ht x]

/-- The open unit-ball cone over a nonnegative vertical spherical cap. -/
def positiveCapCone (t : ℝ) : Set EuclideanThree :=
  {x | ‖x‖ < 1 ∧ t * ‖x‖ ≤ x 2}

/-- The same cone as a concrete subset of a vertical real line times a
horizontal Cartesian plane. -/
def positiveCartesianCap (t : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {p | p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2 < 1 ∧
    0 ≤ p.1 ∧ t ^ 2 * (p.1 ^ 2 + p.2 0 ^ 2 + p.2 1 ^ 2) ≤ p.1 ^ 2}

/-- The product-coordinate cap is measurable. -/
theorem positive_cartesian_cap_measurable (t : ℝ) :
    MeasurableSet (positiveCartesianCap t) := by
  unfold positiveCartesianCap
  measurability

/-- Physical three-dimensional cone volume equals the volume of its
explicit vertical-horizontal Cartesian representation. -/
theorem positive_cap_cone_volume_eq_cartesian {t : ℝ} (ht : 0 ≤ t) :
    volume (positiveCapCone t) = volume (positiveCartesianCap t) := by
  have hpre : euclideanThreeVerticalEquiv ⁻¹' positiveCartesianCap t =
      positiveCapCone t := by
    ext x
    exact (euclidean_positive_cap_cartesian_iff ht x).symm
  rw [← hpre]
  exact euclidean_three_vertical_volume_preserving.measure_preimage
    (positive_cartesian_cap_measurable t).nullMeasurableSet

/-- The horizontal slice of the actual positive cap cone at height `z`.
It is expressed in Cartesian coordinates, with no assumed surface measure. -/
def positiveCapSection (t z : ℝ) : Set (Fin 2 → ℝ) :=
  {v | z ^ 2 + v 0 ^ 2 + v 1 ^ 2 < 1 ∧
    0 ≤ z ∧ t ^ 2 * (z ^ 2 + v 0 ^ 2 + v 1 ^ 2) ≤ z ^ 2}

/-- Tonelli's theorem reduces the true Euclidean cone volume to the
Lebesgue volume of its measurable horizontal slices. -/
theorem positive_cap_cone_volume_sections {t : ℝ} (ht : 0 ≤ t) :
    volume (positiveCapCone t) =
      ∫⁻ z : ℝ, volume (positiveCapSection t z) := by
  rw [positive_cap_cone_volume_eq_cartesian ht]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
    (positiveCartesianCap t) = _
  rw [Measure.prod_apply (positive_cartesian_cap_measurable t)]
  rfl

end Continuance.SourcePairFiltering
