import Continuance.SourcePairFiltering.PurePreparations

/-!
# PUB04 Theorem 5.1: sharp cancelling contrast

The universal response identity determines the difference of the two
class probability vectors. Total variation then bounds its amplitude.
-/

namespace Continuance.SourcePairFiltering

/-- The inverse row a_l(s) in the manuscript. -/
noncomputable def rootContrastCoefficient (l s : Fin 5) : ℝ :=
  classInverseWeight rootClassWeight rootSectorRank rootClassCoefficient l s

/-- Universal cancellation fixes every relation-class difference. -/
theorem root_contrast_difference_forced
    (l : Fin 5) (amplitude : ℝ)
    (plus minus : Fin 5 → ℝ)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ s : Fin 5, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
        amplitude * spectral l) :
    ∀ s, plus s - minus s =
      amplitude * rootContrastCoefficient l s := by
  intro s
  have moments (m : Fin 5) :
      (∑ t : Fin 5, (plus t - minus t) * rootClassCoefficient m t) =
        amplitude * (if m = l then 1 else 0) := by
    let basis : Fin 5 → ℝ := fun q => if q = m then 1 else 0
    have h := response basis
    simpa [basis, classResponse, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_ite_eq', eq_comm] using h
  calc
    plus s - minus s =
        ∑ m : Fin 5,
          (∑ t : Fin 5, (plus t - minus t) * rootClassCoefficient m t) *
            (rootClassWeight s * rootClassCoefficient m s /
              rootSectorRank m) :=
      (root_class_probabilities_from_moments
        (fun t => plus t - minus t) s).symm
    _ = amplitude * rootContrastCoefficient l s := by
      simp_rw [moments]
      simp [rootContrastCoefficient, classInverseWeight]

/-- The total-variation distance of two finite probability vectors
is at most two. -/
theorem class_probability_l1_distance_le_two
    (plus minus : Fin 5 → ℝ)
    (plus_nonnegative : ∀ s, 0 ≤ plus s)
    (minus_nonnegative : ∀ s, 0 ≤ minus s)
    (plus_normalized : ∑ s, plus s = 1)
    (minus_normalized : ∑ s, minus s = 1) :
    (∑ s, |plus s - minus s|) ≤ 2 := by
  calc
    (∑ s, |plus s - minus s|) ≤
        ∑ s, (plus s + minus s) := by
      apply Finset.sum_le_sum
      intro s _
      simpa [abs_of_nonneg (plus_nonnegative s),
        abs_of_nonneg (minus_nonnegative s)] using
          abs_sub_le (plus s) 0 (minus s)
    _ = 2 := by
      rw [Finset.sum_add_distrib, plus_normalized, minus_normalized]
      ring

noncomputable def rootContrastNorm (l : Fin 5) : ℝ :=
  ∑ s, |rootContrastCoefficient l s|

noncomputable def rootContrastPositiveMass (l : Fin 5) : ℝ :=
  ∑ s, max (rootContrastCoefficient l s) 0

/-- The contrast row has positive total variation for every screened
sector, so division by its norm is legitimate. -/
theorem root_contrast_norm_positive (l : Fin 5) (selected_nonzero : l ≠ 0) :
    0 < rootContrastNorm l := by
  fin_cases l <;>
    norm_num [rootContrastNorm, rootContrastCoefficient,
      classInverseWeight, rootClassWeight, rootClassPopulation,
      rootClassCoefficient, rootSectorRank, Fin.sum_univ_five] at *

/-- The positive and negative parts of each nonconstant inverse row
have equal mass, namely half its ℓ¹ norm. -/
theorem root_contrast_positive_mass_eq_half_norm
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    rootContrastPositiveMass l = rootContrastNorm l / 2 := by
  fin_cases l <;>
    norm_num [rootContrastPositiveMass, rootContrastNorm,
      rootContrastCoefficient, classInverseWeight, rootClassWeight,
      rootClassPopulation, rootClassCoefficient, rootSectorRank,
      Fin.sum_univ_five] at *

/-- The manuscript's sharp total-variation upper bound. -/
theorem root_cancelling_contrast_upper_bound
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (amplitude : ℝ) (amplitude_positive : 0 < amplitude)
    (plus minus : Fin 5 → ℝ)
    (plus_nonnegative : ∀ s, 0 ≤ plus s)
    (minus_nonnegative : ∀ s, 0 ≤ minus s)
    (plus_normalized : ∑ s, plus s = 1)
    (minus_normalized : ∑ s, minus s = 1)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ s : Fin 5, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
          amplitude * spectral l) :
    amplitude ≤ 2 / rootContrastNorm l := by
  have forced := root_contrast_difference_forced l amplitude plus minus response
  have distance := class_probability_l1_distance_le_two plus minus
    plus_nonnegative minus_nonnegative plus_normalized minus_normalized
  have distance_eq : (∑ s, |plus s - minus s|) =
      amplitude * rootContrastNorm l := by
    simp_rw [forced]
    simp [rootContrastNorm, abs_mul, abs_of_pos amplitude_positive,
      Finset.mul_sum]
  rw [distance_eq] at distance
  exact (le_div_iff₀ (root_contrast_norm_positive l selected_nonzero)).2
    (by simpa [mul_comm] using distance)

/-- The positive- and negative-part class distributions from the
source's extremal construction. -/
noncomputable def rootExtremalPlus (l s : Fin 5) : ℝ :=
  max (rootContrastCoefficient l s) 0 / rootContrastPositiveMass l

noncomputable def rootExtremalMinus (l s : Fin 5) : ℝ :=
  max (-rootContrastCoefficient l s) 0 / rootContrastPositiveMass l

noncomputable def rootMaxContrast (l : Fin 5) : ℝ :=
  2 / rootContrastNorm l

theorem root_contrast_positive_mass_positive
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    0 < rootContrastPositiveMass l := by
  rw [root_contrast_positive_mass_eq_half_norm l selected_nonzero]
  exact half_pos (root_contrast_norm_positive l selected_nonzero)

/-- The negative part has the same mass as the positive part. -/
theorem root_contrast_negative_mass_eq_positive
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    (∑ s, max (-rootContrastCoefficient l s) 0) =
      rootContrastPositiveMass l := by
  fin_cases l <;>
    norm_num [rootContrastPositiveMass, rootContrastCoefficient,
      classInverseWeight, rootClassWeight, rootClassPopulation,
      rootClassCoefficient, rootSectorRank, Fin.sum_univ_five] at *

/-- Both extremal rows are normalized nonnegative class laws. -/
theorem root_extremal_probabilities
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    (∀ s, 0 ≤ rootExtremalPlus l s ∧ 0 ≤ rootExtremalMinus l s) ∧
    (∑ s, rootExtremalPlus l s) = 1 ∧
    (∑ s, rootExtremalMinus l s) = 1 := by
  have mass_pos := root_contrast_positive_mass_positive l selected_nonzero
  refine ⟨?_, ?_, ?_⟩
  · intro s
    constructor
    · unfold rootExtremalPlus
      positivity
    · unfold rootExtremalMinus
      positivity
  · unfold rootExtremalPlus
    rw [← Finset.sum_div]
    change rootContrastPositiveMass l / rootContrastPositiveMass l = 1
    exact div_self (ne_of_gt mass_pos)
  · unfold rootExtremalMinus
    rw [← Finset.sum_div,
      root_contrast_negative_mass_eq_positive l selected_nonzero]
    exact div_self (ne_of_gt mass_pos)

/-- The two extremal preparations have disjoint relation support. -/
theorem root_extremal_disjoint
    (l s : Fin 5) :
    rootExtremalPlus l s = 0 ∨ rootExtremalMinus l s = 0 := by
  by_cases h : 0 ≤ rootContrastCoefficient l s
  · right
    simp [rootExtremalMinus, max_eq_right (neg_nonpos.mpr h)]
  · left
    simp [rootExtremalPlus, max_eq_right (le_of_lt (lt_of_not_ge h))]

/-- The extremal difference is exactly the inverse row scaled by
the maximum contrast. -/
theorem root_extremal_difference
    (l : Fin 5) (selected_nonzero : l ≠ 0) (s : Fin 5) :
    rootExtremalPlus l s - rootExtremalMinus l s =
      rootMaxContrast l * rootContrastCoefficient l s := by
  unfold rootExtremalPlus rootExtremalMinus rootMaxContrast
  rw [← sub_div, max_zero_sub_max_neg_zero_eq_self]
  rw [root_contrast_positive_mass_eq_half_norm l selected_nonzero]
  have norm_ne := ne_of_gt (root_contrast_norm_positive l selected_nonzero)
  field_simp

theorem root_max_contrast_positive
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    0 < rootMaxContrast l := by
  unfold rootMaxContrast
  exact div_pos (by norm_num) (root_contrast_norm_positive l selected_nonzero)

/-- The extremal rows attain the sharp contrast for every coefficient
vector. -/
theorem root_extremal_response
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (spectral : Fin 5 → ℝ) :
    (∑ s, (rootExtremalPlus l s - rootExtremalMinus l s) *
      classResponse rootClassCoefficient spectral s) =
        rootMaxContrast l * spectral l := by
  simp_rw [root_extremal_difference l selected_nonzero]
  calc
    (∑ s, rootMaxContrast l * rootContrastCoefficient l s *
      classResponse rootClassCoefficient spectral s) =
        rootMaxContrast l *
          (∑ s, rootContrastCoefficient l s *
            classResponse rootClassCoefficient spectral s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = rootMaxContrast l * spectral l := by
      rw [show (∑ s, rootContrastCoefficient l s *
        classResponse rootClassCoefficient spectral s) = spectral l by
          simpa [rootContrastCoefficient] using
            root_class_inverse_recovers_coefficients spectral l]

/-- Equality in the sharp bound fixes both class probability vectors,
not just their difference. -/
theorem root_extremal_unique_at_max
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (plus minus : Fin 5 → ℝ)
    (plus_nonnegative : ∀ s, 0 ≤ plus s)
    (minus_nonnegative : ∀ s, 0 ≤ minus s)
    (plus_normalized : ∑ s, plus s = 1)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ s, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
          rootMaxContrast l * spectral l) :
    plus = rootExtremalPlus l ∧ minus = rootExtremalMinus l := by
  have forced := root_contrast_difference_forced l (rootMaxContrast l)
    plus minus response
  have ext_diff := root_extremal_difference l selected_nonzero
  have same_difference (s : Fin 5) :
      plus s - minus s =
        rootExtremalPlus l s - rootExtremalMinus l s := by
    rw [forced s, ext_diff s]
  have plus_lower (s : Fin 5) : rootExtremalPlus l s ≤ plus s := by
    rcases root_extremal_disjoint l s with hplus | hminus
    · rw [hplus]
      exact plus_nonnegative s
    · have h := same_difference s
      rw [hminus] at h
      linarith [minus_nonnegative s]
  have ext_norm := (root_extremal_probabilities l selected_nonzero).2.1
  have difference_nonnegative (s : Fin 5) :
      0 ≤ plus s - rootExtremalPlus l s := sub_nonneg.mpr (plus_lower s)
  have difference_sum :
      (∑ s, (plus s - rootExtremalPlus l s)) = 0 := by
    rw [Finset.sum_sub_distrib, plus_normalized, ext_norm]
    ring
  have plus_equal : plus = rootExtremalPlus l := by
    funext s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => difference_nonnegative s)).mp difference_sum s
      (Finset.mem_univ s)
    linarith
  refine ⟨plus_equal, ?_⟩
  funext s
  have h := same_difference s
  rw [plus_equal] at h
  linarith

/-- The four exact maximum contrasts reported by the source table. -/
theorem root_max_contrast_values :
    rootMaxContrast 1 = 240 / 29 ∧
    rootMaxContrast 2 = 40 / 3 ∧
    rootMaxContrast 3 = 80 ∧
    rootMaxContrast 4 = 30 := by
  norm_num [rootMaxContrast, rootContrastNorm, rootContrastCoefficient,
    classInverseWeight, rootClassWeight, rootClassPopulation,
    rootClassCoefficient, rootSectorRank, Fin.sum_univ_five]

/-- Every extremal class law lifts to a uniform-marginal joint law
whenever the relation has the source's regular populations. -/
theorem root_extremal_uniform_marginal_lifts
    {label : Type*} [Fintype label] [Nonempty label]
    (relation : label → label → Fin 5)
    (regular_rows : RegularRows relation rootClassPopulation)
    (regular_columns : RegularColumns relation rootClassPopulation)
    (l : Fin 5) (selected_nonzero : l ≠ 0) :
    ((∀ i j, 0 ≤ classPreparation relation rootClassPopulation
      (rootExtremalPlus l) i j) ∧
     (∀ i, (∑ j, classPreparation relation rootClassPopulation
      (rootExtremalPlus l) i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∀ j, (∑ i, classPreparation relation rootClassPopulation
      (rootExtremalPlus l) i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∑ i, ∑ j, classPreparation relation rootClassPopulation
      (rootExtremalPlus l) i j) = 1) ∧
    ((∀ i j, 0 ≤ classPreparation relation rootClassPopulation
      (rootExtremalMinus l) i j) ∧
     (∀ i, (∑ j, classPreparation relation rootClassPopulation
      (rootExtremalMinus l) i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∀ j, (∑ i, classPreparation relation rootClassPopulation
      (rootExtremalMinus l) i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∑ i, ∑ j, classPreparation relation rootClassPopulation
      (rootExtremalMinus l) i j) = 1) := by
  have laws := root_extremal_probabilities l selected_nonzero
  exact ⟨class_preparation_is_uniform_joint_law relation rootClassPopulation
      (rootExtremalPlus l) root_class_population_positive regular_rows
      regular_columns (fun s => (laws.1 s).1) laws.2.1,
    class_preparation_is_uniform_joint_law relation rootClassPopulation
      (rootExtremalMinus l) root_class_population_positive regular_rows
      regular_columns (fun s => (laws.1 s).2) laws.2.2⟩

/-- The total probability assigned to a relation class by any joint
label distribution. No uniformity within the class is assumed. -/
noncomputable def rootRelationTotal
    {label : Type*} [Fintype label]
    (relation : label → label → Fin 5)
    (joint : Matrix label label ℝ) (s : Fin 5) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ with relation i j = s, joint i j

theorem root_relation_totals_nonnegative
    {label : Type*} [Fintype label]
    (relation : label → label → Fin 5)
    (joint : Matrix label label ℝ)
    (joint_nonnegative : ∀ i j, 0 ≤ joint i j)
    (s : Fin 5) :
    0 ≤ rootRelationTotal relation joint s := by
  unfold rootRelationTotal
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact joint_nonnegative i j

theorem root_relation_totals_normalized
    {label : Type*} [Fintype label]
    (relation : label → label → Fin 5)
    (joint : Matrix label label ℝ)
    (joint_normalized : (∑ i, ∑ j, joint i j) = 1) :
    (∑ s, rootRelationTotal relation joint s) = 1 := by
  calc
    (∑ s, rootRelationTotal relation joint s) =
        ∑ s, ∑ i, ∑ j ∈ Finset.univ with relation i j = s,
          joint i j := rfl
    _ = ∑ i, ∑ s, ∑ j ∈ Finset.univ with relation i j = s,
          joint i j := Finset.sum_comm
    _ = ∑ i, ∑ j, joint i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_fiberwise Finset.univ (relation i) (joint i)
    _ = 1 := joint_normalized

/-- If the readout is constant within each relation class, arbitrary
joint-label laws affect it only through their relation totals. -/
theorem root_joint_response_eq_relation_totals
    {label : Type*} [Fintype label]
    (relation : label → label → Fin 5)
    (joint : Matrix label label ℝ)
    (spectral : Fin 5 → ℝ) :
    (∑ i, ∑ j, joint i j *
      classResponse rootClassCoefficient spectral (relation i j)) =
      ∑ s, rootRelationTotal relation joint s *
        classResponse rootClassCoefficient spectral s := by
  calc
    (∑ i, ∑ j, joint i j *
      classResponse rootClassCoefficient spectral (relation i j)) =
        ∑ i, ∑ s, ∑ j ∈ Finset.univ with relation i j = s,
          joint i j *
            classResponse rootClassCoefficient spectral (relation i j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_fiberwise Finset.univ (relation i)
        (fun j => joint i j *
          classResponse rootClassCoefficient spectral (relation i j))).symm
    _ = ∑ s, ∑ i, ∑ j ∈ Finset.univ with relation i j = s,
          joint i j * classResponse rootClassCoefficient spectral s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ s, rootRelationTotal relation joint s *
        classResponse rootClassCoefficient spectral s := by
      apply Finset.sum_congr rfl
      intro s _
      unfold rootRelationTotal
      simp [Finset.sum_mul]

/-- The same sharp bound applies to every joint-label preparation
whose response depends only on this relation table. Its class totals
need not arise from a class-uniform joint law. -/
theorem root_arbitrary_joint_contrast_upper_bound
    {label : Type*} [Fintype label]
    (relation : label → label → Fin 5)
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (amplitude : ℝ) (amplitude_positive : 0 < amplitude)
    (plus minus : Matrix label label ℝ)
    (plus_nonnegative : ∀ i j, 0 ≤ plus i j)
    (minus_nonnegative : ∀ i j, 0 ≤ minus i j)
    (plus_normalized : (∑ i, ∑ j, plus i j) = 1)
    (minus_normalized : (∑ i, ∑ j, minus i j) = 1)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ i, ∑ j, (plus i j - minus i j) *
        classResponse rootClassCoefficient spectral (relation i j)) =
          amplitude * spectral l) :
    amplitude ≤ 2 / rootContrastNorm l := by
  let plus_totals := rootRelationTotal relation plus
  let minus_totals := rootRelationTotal relation minus
  have totals_response (spectral : Fin 5 → ℝ) :
      (∑ s, (plus_totals s - minus_totals s) *
        classResponse rootClassCoefficient spectral s) =
          amplitude * spectral l := by
    calc
      (∑ s, (plus_totals s - minus_totals s) *
        classResponse rootClassCoefficient spectral s) =
          (∑ s, plus_totals s *
            classResponse rootClassCoefficient spectral s) -
          (∑ s, minus_totals s *
            classResponse rootClassCoefficient spectral s) := by
        simp [sub_mul, Finset.sum_sub_distrib]
      _ = (∑ i, ∑ j, plus i j *
            classResponse rootClassCoefficient spectral (relation i j)) -
          (∑ i, ∑ j, minus i j *
            classResponse rootClassCoefficient spectral (relation i j)) := by
        rw [root_joint_response_eq_relation_totals relation plus spectral,
          root_joint_response_eq_relation_totals relation minus spectral]
      _ = ∑ i, ∑ j, (plus i j - minus i j) *
          classResponse rootClassCoefficient spectral (relation i j) := by
        simp [sub_mul, Finset.sum_sub_distrib]
      _ = amplitude * spectral l := response spectral
  exact root_cancelling_contrast_upper_bound l selected_nonzero
    amplitude amplitude_positive plus_totals minus_totals
    (root_relation_totals_nonnegative relation plus plus_nonnegative)
    (root_relation_totals_nonnegative relation minus minus_nonnegative)
    (root_relation_totals_normalized relation plus plus_normalized)
    (root_relation_totals_normalized relation minus minus_normalized)
    totals_response

/-- PUB04 Theorem 5.1 on its exact five-class table. The universal
response condition fixes the signed class difference, and total
variation gives a sharp contrast attained uniquely by disjoint
positive/negative parts. -/
theorem largest_cancelling_contrast
    (l : Fin 5) (selected_nonzero : l ≠ 0)
    (amplitude : ℝ) (amplitude_positive : 0 < amplitude)
    (plus minus : Fin 5 → ℝ)
    (plus_nonnegative : ∀ s, 0 ≤ plus s)
    (minus_nonnegative : ∀ s, 0 ≤ minus s)
    (plus_normalized : ∑ s, plus s = 1)
    (minus_normalized : ∑ s, minus s = 1)
    (response : ∀ spectral : Fin 5 → ℝ,
      (∑ s, (plus s - minus s) *
        classResponse rootClassCoefficient spectral s) =
          amplitude * spectral l) :
    amplitude ≤ 2 / rootContrastNorm l ∧
    (amplitude = rootMaxContrast l →
      plus = rootExtremalPlus l ∧ minus = rootExtremalMinus l) ∧
    ((∀ s, 0 ≤ rootExtremalPlus l s ∧ 0 ≤ rootExtremalMinus l s) ∧
      (∑ s, rootExtremalPlus l s) = 1 ∧
      (∑ s, rootExtremalMinus l s) = 1) ∧
    (∀ spectral : Fin 5 → ℝ,
      (∑ s, (rootExtremalPlus l s - rootExtremalMinus l s) *
        classResponse rootClassCoefficient spectral s) =
          rootMaxContrast l * spectral l) ∧
    (∀ s, rootExtremalPlus l s = 0 ∨ rootExtremalMinus l s = 0) := by
  refine ⟨?_, ?_, root_extremal_probabilities l selected_nonzero,
    root_extremal_response l selected_nonzero, root_extremal_disjoint l⟩
  · exact root_cancelling_contrast_upper_bound l selected_nonzero
      amplitude amplitude_positive plus minus plus_nonnegative minus_nonnegative
      plus_normalized minus_normalized response
  · intro equality
    subst amplitude
    exact root_extremal_unique_at_max l selected_nonzero plus minus
      plus_nonnegative minus_nonnegative plus_normalized response

end Continuance.SourcePairFiltering
