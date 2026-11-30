import Continuance.SourcePairFiltering.Allocation

/-!
# PUB04 Proposition 8.1: preparation leakage

The readout range controls a zero-mass signed preparation error.
The proof centres every class response at the midpoint of its
minimum and maximum before applying the triangle inequality.
-/

namespace Continuance.SourcePairFiltering

variable {relationClass : Type*} [Fintype relationClass]

/-- Total variation of a finite signed mass-zero error. -/
noncomputable def signedTotalVariation (error : relationClass → ℝ) : ℝ :=
  (∑ s, |error s|) / 2

/-- A mass-zero signed error changes a bounded class readout by at
most its total variation times the range of that readout. -/
theorem zero_mass_readout_range_bound
    (error response : relationClass → ℝ)
    (lower upper : ℝ)
    (zero_mass : (∑ s, error s) = 0)
    (bounded : ∀ s, lower ≤ response s ∧ response s ≤ upper) :
    |∑ s, error s * response s| ≤
      signedTotalVariation error * (upper - lower) := by
  let centre := (upper + lower) / 2
  have centred :
      (∑ s, error s * (response s - centre)) =
        (∑ s, error s * response s) := by
    simp only [mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, zero_mass, zero_mul, sub_zero]
  have pointwise (s : relationClass) :
      |response s - centre| ≤ (upper - lower) / 2 := by
    rw [abs_le]
    constructor <;> dsimp [centre] <;> linarith [(bounded s).1, (bounded s).2]
  calc
    |∑ s, error s * response s| =
        |∑ s, error s * (response s - centre)| := by rw [centred]
    _ ≤ ∑ s, |error s * (response s - centre)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, |error s| * ((upper - lower) / 2) := by
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (pointwise s) (abs_nonneg _)
    _ = signedTotalVariation error * (upper - lower) := by
        simp [signedTotalVariation, ← Finset.sum_mul]
        ring

/-- A normalized nominal and actual class law have a mass-zero
signed difference. -/
theorem normalized_preparation_error_zero_mass
    (actual nominal : relationClass → ℝ)
    (actual_normalized : (∑ s, actual s) = 1)
    (nominal_normalized : (∑ s, nominal s) = 1) :
    (∑ s, (actual s - nominal s)) = 0 := by
  calc
    (∑ s, (actual s - nominal s)) =
        (∑ s, actual s) - (∑ s, nominal s) := by
      simp [Finset.sum_sub_distrib]
    _ = 0 := by rw [actual_normalized, nominal_normalized]; ring

/-- Both preparation errors together obey the source's contrast
leakage bound for any fixed class response range. -/
theorem two_preparation_leakage_bound
    (errorPlus errorMinus response : relationClass → ℝ)
    (contrast lower upper : ℝ)
    (contrast_positive : 0 < contrast)
    (plus_zero_mass : (∑ s, errorPlus s) = 0)
    (minus_zero_mass : (∑ s, errorMinus s) = 0)
    (bounded : ∀ s, lower ≤ response s ∧ response s ≤ upper) :
    |(∑ s, (errorPlus s - errorMinus s) * response s) /
        contrast| ≤
      (signedTotalVariation errorPlus +
        signedTotalVariation errorMinus) / contrast *
        (upper - lower) := by
  have hp := zero_mass_readout_range_bound errorPlus response
    lower upper plus_zero_mass bounded
  have hm := zero_mass_readout_range_bound errorMinus response
    lower upper minus_zero_mass bounded
  have hsum :
      (∑ s, (errorPlus s - errorMinus s) * response s) =
        (∑ s, errorPlus s * response s) -
          (∑ s, errorMinus s * response s) := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [hsum, abs_div, abs_of_pos contrast_positive]
  have htri := abs_sub
    (∑ s, errorPlus s * response s)
    (∑ s, errorMinus s * response s)
  have hbound :
      |(∑ s, errorPlus s * response s) -
        (∑ s, errorMinus s * response s)| ≤
        (signedTotalVariation errorPlus +
          signedTotalVariation errorMinus) * (upper - lower) := by
    calc
      _ ≤ |∑ s, errorPlus s * response s| +
          |∑ s, errorMinus s * response s| := htri
      _ ≤ signedTotalVariation errorPlus * (upper - lower) +
          signedTotalVariation errorMinus * (upper - lower) := add_le_add hp hm
      _ = _ := by ring
  have hdiv := (div_le_div_iff_of_pos_right contrast_positive).2 hbound
  convert hdiv using 1
  ring

/-- The source's displayed bound uses the actual maximum and
minimum of the finite class-response table. -/
theorem preparation_leakage_max_min_bound [Nonempty relationClass]
    (errorPlus errorMinus response : relationClass → ℝ)
    (contrast : ℝ)
    (contrast_positive : 0 < contrast)
    (plus_zero_mass : (∑ s, errorPlus s) = 0)
    (minus_zero_mass : (∑ s, errorMinus s) = 0) :
    |(∑ s, (errorPlus s - errorMinus s) * response s) /
        contrast| ≤
      (signedTotalVariation errorPlus +
        signedTotalVariation errorMinus) / contrast *
        ((Finset.univ.sup' Finset.univ_nonempty response) -
          (Finset.univ.inf' Finset.univ_nonempty response)) := by
  apply two_preparation_leakage_bound errorPlus errorMinus response
    contrast (Finset.univ.inf' Finset.univ_nonempty response)
      (Finset.univ.sup' Finset.univ_nonempty response)
      contrast_positive plus_zero_mass minus_zero_mass
  intro s
  exact ⟨Finset.inf'_le response (Finset.mem_univ s),
    Finset.le_sup' response (Finset.mem_univ s)⟩

/-- If each actual and nominal preparation is normalized, the
measured-minus-ideal contrast obeys the source's finite response
range bound. -/
theorem normalized_preparation_leakage_bound [Nonempty relationClass]
    (actualPlus actualMinus nominalPlus nominalMinus response :
      relationClass → ℝ)
    (contrast : ℝ)
    (contrast_positive : 0 < contrast)
    (actual_plus_normalized : (∑ s, actualPlus s) = 1)
    (actual_minus_normalized : (∑ s, actualMinus s) = 1)
    (nominal_plus_normalized : (∑ s, nominalPlus s) = 1)
    (nominal_minus_normalized : (∑ s, nominalMinus s) = 1) :
    |((∑ s, actualPlus s * response s) -
        (∑ s, actualMinus s * response s)) / contrast -
      ((∑ s, nominalPlus s * response s) -
        (∑ s, nominalMinus s * response s)) / contrast| ≤
      (signedTotalVariation (fun s => actualPlus s - nominalPlus s) +
        signedTotalVariation (fun s => actualMinus s - nominalMinus s)) /
        contrast *
        ((Finset.univ.sup' Finset.univ_nonempty response) -
          (Finset.univ.inf' Finset.univ_nonempty response)) := by
  have h := preparation_leakage_max_min_bound
    (fun s => actualPlus s - nominalPlus s)
    (fun s => actualMinus s - nominalMinus s)
    response contrast contrast_positive
    (normalized_preparation_error_zero_mass actualPlus nominalPlus
      actual_plus_normalized nominal_plus_normalized)
    (normalized_preparation_error_zero_mass actualMinus nominalMinus
      actual_minus_normalized nominal_minus_normalized)
  convert h using 1
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- An ideal design known to isolate one sector inherits exactly the
same bound for the measured sector estimate. -/
theorem preparation_leakage_sector_bound [Nonempty relationClass]
    (actualPlus actualMinus nominalPlus nominalMinus response :
      relationClass → ℝ)
    (contrast sectorValue : ℝ)
    (contrast_positive : 0 < contrast)
    (actual_plus_normalized : (∑ s, actualPlus s) = 1)
    (actual_minus_normalized : (∑ s, actualMinus s) = 1)
    (nominal_plus_normalized : (∑ s, nominalPlus s) = 1)
    (nominal_minus_normalized : (∑ s, nominalMinus s) = 1)
    (ideal_sector :
      ((∑ s, nominalPlus s * response s) -
        (∑ s, nominalMinus s * response s)) / contrast = sectorValue) :
    |((∑ s, actualPlus s * response s) -
        (∑ s, actualMinus s * response s)) / contrast -
      sectorValue| ≤
      (signedTotalVariation (fun s => actualPlus s - nominalPlus s) +
        signedTotalVariation (fun s => actualMinus s - nominalMinus s)) /
        contrast *
        ((Finset.univ.sup' Finset.univ_nonempty response) -
          (Finset.univ.inf' Finset.univ_nonempty response)) := by
  simpa only [ideal_sector] using
    normalized_preparation_leakage_bound
      actualPlus actualMinus nominalPlus nominalMinus response contrast
      contrast_positive actual_plus_normalized actual_minus_normalized
      nominal_plus_normalized nominal_minus_normalized

end Continuance.SourcePairFiltering
