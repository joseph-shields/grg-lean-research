import Mathlib.Tactic

/-!
# PUB04 Proposition 4.1: regular relation-relationClass lifts and weighted inversion

The finite relationClass calculation is stated with the exact row and column
population conditions used by the manuscript. Its root-graph instance
is a separate finite certificate obligation.
-/

namespace Continuance.SourcePairFiltering

variable {label relationClass sector : Type*}
variable [Fintype label] [Fintype relationClass] [Fintype sector]
variable [DecidableEq relationClass] [DecidableEq sector]

/-- Lift a probability vector on relation classes to a joint label law. -/
noncomputable def classPreparation
    (relation : label → label → relationClass) (population : relationClass → ℕ)
    (probability : relationClass → ℝ) (i j : label) : ℝ :=
  probability (relation i j) /
    ((Fintype.card label : ℝ) * (population (relation i j) : ℝ))

/-- Each fixed first label sees the declared population of every relationClass. -/
def RegularRows (relation : label → label → relationClass)
    (population : relationClass → ℕ) : Prop :=
  ∀ i s, (Finset.univ.filter (fun j => relation i j = s)).card = population s

/-- Each fixed second label sees the same relationClass population. -/
def RegularColumns (relation : label → label → relationClass)
    (population : relationClass → ℕ) : Prop :=
  ∀ j s, (Finset.univ.filter (fun i => relation i j = s)).card = population s

omit [Fintype relationClass] [DecidableEq relationClass] in
/-- A class lift has nonnegative entries when the class probabilities do. -/
theorem class_preparation_nonnegative [Nonempty label]
    (relation : label → label → relationClass) (population : relationClass → ℕ)
    (probability : relationClass → ℝ)
    (probability_nonnegative : ∀ s, 0 ≤ probability s)
    (i j : label) :
    0 ≤ classPreparation relation population probability i j := by
  unfold classPreparation
  exact div_nonneg (probability_nonnegative _) (by positivity)

/-- The class-fiber sum reduces a row marginal to the probability total. -/
theorem class_preparation_row_marginal [Nonempty label]
    (relation : label → label → relationClass) (population : relationClass → ℕ)
    (probability : relationClass → ℝ)
    (population_positive : ∀ s, 0 < population s)
    (regular : RegularRows relation population)
    (probability_normalized : ∑ s, probability s = 1)
    (i : label) :
    (∑ j, classPreparation relation population probability i j) =
      1 / (Fintype.card label : ℝ) := by
  have count_positive : 0 < (Fintype.card label : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have fiber (s : relationClass) :
      (∑ j ∈ Finset.univ with relation i j = s,
        classPreparation relation population probability i j) =
        probability s / (Fintype.card label : ℝ) := by
    have entry (j : label)
        (hj : j ∈ Finset.univ.filter (fun j => relation i j = s)) :
        classPreparation relation population probability i j =
          probability s /
            ((Fintype.card label : ℝ) * (population s : ℝ)) := by
      simp [classPreparation, (Finset.mem_filter.mp hj).2]
    simp_rw [Finset.sum_congr rfl entry]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [regular i s]
    have pop_positive : 0 < (population s : ℝ) := by
      exact_mod_cast population_positive s
    field_simp
  calc
    (∑ j, classPreparation relation population probability i j) =
        ∑ s, ∑ j ∈ Finset.univ with relation i j = s,
          classPreparation relation population probability i j := by
      symm
      exact Finset.sum_fiberwise Finset.univ (relation i)
        (fun j => classPreparation relation population probability i j)
    _ = ∑ s, probability s / (Fintype.card label : ℝ) := by
      apply Finset.sum_congr rfl
      intro s _
      exact fiber s
    _ = 1 / (Fintype.card label : ℝ) := by
      rw [← Finset.sum_div, probability_normalized]

/-- Regular columns give the second uniform marginal. -/
theorem class_preparation_column_marginal [Nonempty label]
    (relation : label → label → relationClass) (population : relationClass → ℕ)
    (probability : relationClass → ℝ)
    (population_positive : ∀ s, 0 < population s)
    (regular : RegularColumns relation population)
    (probability_normalized : ∑ s, probability s = 1)
    (j : label) :
    (∑ i, classPreparation relation population probability i j) =
      1 / (Fintype.card label : ℝ) := by
  let reversed : label → label → relationClass := fun i j => relation j i
  have reversed_regular : RegularRows reversed population := by
    intro i s
    exact regular i s
  simpa [reversed, classPreparation] using
    class_preparation_row_marginal reversed population probability
      population_positive reversed_regular probability_normalized j

/-- The relationClass lift is a normalized probability distribution with both
uniform marginals. -/
theorem class_preparation_is_uniform_joint_law [Nonempty label]
    (relation : label → label → relationClass) (population : relationClass → ℕ)
    (probability : relationClass → ℝ)
    (population_positive : ∀ s, 0 < population s)
    (regular_rows : RegularRows relation population)
    (regular_columns : RegularColumns relation population)
    (probability_nonnegative : ∀ s, 0 ≤ probability s)
    (probability_normalized : ∑ s, probability s = 1) :
    (∀ i j, 0 ≤ classPreparation relation population probability i j) ∧
    (∀ i, (∑ j, classPreparation relation population probability i j) =
      1 / (Fintype.card label : ℝ)) ∧
    (∀ j, (∑ i, classPreparation relation population probability i j) =
      1 / (Fintype.card label : ℝ)) ∧
    (∑ i, ∑ j, classPreparation relation population probability i j) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact class_preparation_nonnegative relation population probability
      probability_nonnegative i j
  · intro i
    exact class_preparation_row_marginal relation population probability
      population_positive regular_rows probability_normalized i
  · intro j
    exact class_preparation_column_marginal relation population probability
      population_positive regular_columns probability_normalized j
  · simp [class_preparation_row_marginal relation population probability
      population_positive regular_rows probability_normalized]

/-- The five class means in the source are an instance of this finite
coefficient-table response. -/
noncomputable def classResponse
    (coefficients : sector → relationClass → ℝ)
    (spectral : sector → ℝ) (s : relationClass) : ℝ :=
  ∑ l, coefficients l s * spectral l

/-- The source's inverse row, with w_s=n_s/N and d_l the spectral rank. -/
noncomputable def classInverseWeight
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ)
    (l : sector) (s : relationClass) : ℝ :=
  weights s * coefficients l s / ranks l

/-- The source's weighted coefficient-table orthogonality identity. -/
def WeightedClassOrthogonality
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ) : Prop :=
  ∀ l m, (∑ s, weights s * coefficients l s * coefficients m s) =
    if l = m then ranks l else 0

omit [DecidableEq relationClass] in
/-- Exact recovery of every spectral coefficient from the class means. -/
theorem class_inverse_recovers_coefficients
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ)
    (orthogonal : WeightedClassOrthogonality weights ranks coefficients)
    (rank_nonzero : ∀ l, ranks l ≠ 0)
    (spectral : sector → ℝ) (l : sector) :
    (∑ s, classInverseWeight weights ranks coefficients l s *
      classResponse coefficients spectral s) = spectral l := by
  unfold classInverseWeight classResponse
  calc
    (∑ s, weights s * coefficients l s / ranks l *
      ∑ m, coefficients m s * spectral m) =
        ∑ s, ∑ m, weights s * coefficients l s / ranks l *
          (coefficients m s * spectral m) := by simp [Finset.mul_sum]
    _ = ∑ m, ∑ s, weights s * coefficients l s / ranks l *
          (coefficients m s * spectral m) := Finset.sum_comm
    _ = ∑ m, ((∑ s, weights s * coefficients l s * coefficients m s) /
          ranks l) * spectral m := by
      apply Finset.sum_congr rfl
      intro m _
      calc
        (∑ s, weights s * coefficients l s / ranks l *
          (coefficients m s * spectral m)) =
            ∑ s, (weights s * coefficients l s * coefficients m s /
              ranks l) * spectral m := by
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = ((∑ s, weights s * coefficients l s * coefficients m s) /
            ranks l) * spectral m := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = spectral l := by
      change (∀ a b, (∑ s, weights s * coefficients a s * coefficients b s) =
        if a = b then ranks a else 0) at orthogonal
      simp_rw [orthogonal]
      have term (m : sector) :
          (if l = m then ranks l else 0) / ranks l * spectral m =
            if l = m then spectral m else 0 := by
        by_cases h : l = m
        · subst m
          simp [rank_nonzero l]
        · simp [h]
      simp_rw [term]
      simp

/-- The weighted coordinate transform, written with separate square
roots for the denominator algebra. -/
noncomputable def weightedClassTransform
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ) :
    Matrix sector relationClass ℝ :=
  fun l s => Real.sqrt (weights s) / Real.sqrt (ranks l) * coefficients l s

omit [Fintype relationClass] [Fintype sector]
  [DecidableEq relationClass] [DecidableEq sector] in
/-- This definition is the exact square-root ratio printed in the source. -/
theorem weighted_class_transform_source_formula
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weights s)
    (l : sector) (s : relationClass) :
    weightedClassTransform weights ranks coefficients l s =
      Real.sqrt (weights s / ranks l) * coefficients l s := by
  simp [weightedClassTransform, Real.sqrt_div (weight_nonnegative s)]

omit [Fintype sector] [DecidableEq relationClass] in
/-- Source orthogonality makes the weighted inverse an orthogonal
row transform, so its Euclidean condition number is one in these
coordinates. -/
theorem weighted_class_transform_orthogonal
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weights s)
    (rank_positive : ∀ l, 0 < ranks l)
    (orthogonal : WeightedClassOrthogonality weights ranks coefficients) :
    weightedClassTransform weights ranks coefficients *
      (weightedClassTransform weights ranks coefficients).transpose = 1 := by
  ext l m
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, weightedClassTransform]
  have sqrt_l_pos : 0 < Real.sqrt (ranks l) := Real.sqrt_pos.2 (rank_positive l)
  have sqrt_m_pos : 0 < Real.sqrt (ranks m) := Real.sqrt_pos.2 (rank_positive m)
  calc
    (∑ s, (Real.sqrt (weights s) / Real.sqrt (ranks l) * coefficients l s) *
      (Real.sqrt (weights s) / Real.sqrt (ranks m) * coefficients m s)) =
        (∑ s, weights s * coefficients l s * coefficients m s) /
          (Real.sqrt (ranks l) * Real.sqrt (ranks m)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _
      calc
        (Real.sqrt (weights s) / Real.sqrt (ranks l) * coefficients l s) *
            (Real.sqrt (weights s) / Real.sqrt (ranks m) * coefficients m s) =
          (Real.sqrt (weights s) * Real.sqrt (weights s)) *
            coefficients l s * coefficients m s /
              (Real.sqrt (ranks l) * Real.sqrt (ranks m)) := by ring
        _ = weights s * coefficients l s * coefficients m s /
              (Real.sqrt (ranks l) * Real.sqrt (ranks m)) := by
          rw [Real.mul_self_sqrt (weight_nonnegative s)]
    _ = (if l = m then ranks l else 0) /
          (Real.sqrt (ranks l) * Real.sqrt (ranks m)) := orthogonal l m ▸ rfl
    _ = if l = m then 1 else 0 := by
      by_cases h : l = m
      · subst m
        simp only [ite_true]
        rw [← pow_two, Real.sq_sqrt (le_of_lt (rank_positive l))]
        exact div_self (ne_of_gt (rank_positive l))
      · simp [h]

omit [DecidableEq relationClass] in
/-- The orthogonal transform maps the source's weighted class data
to the weighted spectral coefficients. -/
theorem weighted_class_transform_recovers_coordinates
    (weights : relationClass → ℝ) (ranks : sector → ℝ)
    (coefficients : sector → relationClass → ℝ)
    (weight_nonnegative : ∀ s, 0 ≤ weights s)
    (rank_positive : ∀ l, 0 < ranks l)
    (orthogonal : WeightedClassOrthogonality weights ranks coefficients)
    (spectral : sector → ℝ) :
    (weightedClassTransform weights ranks coefficients).mulVec
      (fun s => Real.sqrt (weights s) * classResponse coefficients spectral s) =
      (fun l => Real.sqrt (ranks l) * spectral l) := by
  funext l
  rw [Matrix.mulVec, dotProduct]
  have square : Real.sqrt (ranks l) * Real.sqrt (ranks l) = ranks l :=
    Real.mul_self_sqrt (le_of_lt (rank_positive l))
  have sqrt_nonzero : Real.sqrt (ranks l) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (rank_positive l))
  calc
    (∑ s, weightedClassTransform weights ranks coefficients l s *
      (Real.sqrt (weights s) * classResponse coefficients spectral s)) =
        Real.sqrt (ranks l) *
          (∑ s, classInverseWeight weights ranks coefficients l s *
            classResponse coefficients spectral s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [weightedClassTransform, classInverseWeight]
      calc
        Real.sqrt (weights s) / Real.sqrt (ranks l) * coefficients l s *
            (Real.sqrt (weights s) * classResponse coefficients spectral s) =
          (Real.sqrt (weights s) * Real.sqrt (weights s)) *
            coefficients l s * classResponse coefficients spectral s /
              Real.sqrt (ranks l) := by ring
        _ = weights s * coefficients l s *
              classResponse coefficients spectral s / Real.sqrt (ranks l) := by
          rw [Real.mul_self_sqrt (weight_nonnegative s)]
        _ = Real.sqrt (ranks l) *
            (weights s * coefficients l s / ranks l *
              classResponse coefficients spectral s) := by
          apply (div_eq_iff sqrt_nonzero).2
          field_simp [ne_of_gt (rank_positive l)]
          rw [Real.sq_sqrt (le_of_lt (rank_positive l))]
    _ = Real.sqrt (ranks l) * spectral l := by
      rw [class_inverse_recovers_coefficients weights ranks coefficients
        orthogonal (fun l => ne_of_gt (rank_positive l)) spectral l]

/-- The manuscript's five root-relation populations in the order
inner products 2, 1, 0, -1, -2. -/
def rootClassPopulation : Fin 5 → ℕ := ![1, 56, 126, 56, 1]

/-- The five spectral projector ranks in level order 0, 28, 48, 58, 60. -/
def rootSectorRank : Fin 5 → ℝ := ![1, 8, 35, 112, 84]

/-- The exact integer response table printed in PUB04. -/
def rootClassCoefficient : Fin 5 → Fin 5 → ℝ :=
  ![![1, 1, 1, 1, 1],
    ![8, 4, 0, -4, -8],
    ![35, 5, -5, 5, 35],
    ![112, -4, 0, 4, -112],
    ![84, -6, 4, -6, 84]]

noncomputable def rootClassWeight (s : Fin 5) : ℝ :=
  rootClassPopulation s / 240

/-- The displayed populations have the declared 240-label total. -/
theorem root_class_populations_sum :
    (∑ s, rootClassPopulation s) = 240 := by
  decide

theorem root_class_population_positive (s : Fin 5) :
    0 < rootClassPopulation s := by
  fin_cases s <;> decide

theorem root_class_weight_nonnegative (s : Fin 5) :
    0 ≤ rootClassWeight s := by
  fin_cases s <;> norm_num [rootClassWeight, rootClassPopulation]

theorem root_sector_rank_positive (l : Fin 5) :
    0 < rootSectorRank l := by
  fin_cases l <;> norm_num [rootSectorRank]

/-- Exact rational arithmetic certifies all 25 weighted row pairings
of the manuscript's five-by-five table. -/
theorem root_class_table_weighted_orthogonality :
    WeightedClassOrthogonality rootClassWeight rootSectorRank
      rootClassCoefficient := by
  intro l m
  fin_cases l <;> fin_cases m <;>
    norm_num [WeightedClassOrthogonality, rootClassWeight,
      rootClassPopulation, rootSectorRank, rootClassCoefficient,
      Fin.sum_univ_five]

/-- The exact printed table recovers all five coefficients for every
real spectral response vector. -/
theorem root_class_inverse_recovers_coefficients
    (spectral : Fin 5 → ℝ) (l : Fin 5) :
    (∑ s, classInverseWeight rootClassWeight rootSectorRank
      rootClassCoefficient l s *
        classResponse rootClassCoefficient spectral s) = spectral l := by
  exact class_inverse_recovers_coefficients rootClassWeight rootSectorRank
    rootClassCoefficient root_class_table_weighted_orthogonality
    (fun l => ne_of_gt (root_sector_rank_positive l)) spectral l

/-- The source's exact five-by-five weighted response matrix has
orthonormal rows. -/
theorem root_class_weighted_transform_orthogonal :
    weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient *
      (weightedClassTransform rootClassWeight rootSectorRank
        rootClassCoefficient).transpose = 1 := by
  exact weighted_class_transform_orthogonal rootClassWeight rootSectorRank
    rootClassCoefficient root_class_weight_nonnegative
    root_sector_rank_positive root_class_table_weighted_orthogonality

theorem root_class_weighted_coordinates
    (spectral : Fin 5 → ℝ) :
    (weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient).mulVec
        (fun s => Real.sqrt (rootClassWeight s) *
          classResponse rootClassCoefficient spectral s) =
      (fun l => Real.sqrt (rootSectorRank l) * spectral l) := by
  exact weighted_class_transform_recovers_coordinates rootClassWeight
    rootSectorRank rootClassCoefficient root_class_weight_nonnegative
    root_sector_rank_positive root_class_table_weighted_orthogonality spectral

/-- PUB04 Proposition 4.1 under the explicitly stated relation-count
conditions. Its numerical table and inverse are checked above; the
particular 240-root relation-count certificate remains separate. -/
theorem class_preparation_and_exact_inverse
    {label : Type*} [Fintype label] [Nonempty label]
    (relation : label → label → Fin 5)
    (regular_rows : RegularRows relation rootClassPopulation)
    (regular_columns : RegularColumns relation rootClassPopulation)
    (probability : Fin 5 → ℝ)
    (probability_nonnegative : ∀ s, 0 ≤ probability s)
    (probability_normalized : ∑ s, probability s = 1)
    (spectral : Fin 5 → ℝ) :
    ((∀ i j, 0 ≤ classPreparation relation rootClassPopulation
      probability i j) ∧
     (∀ i, (∑ j, classPreparation relation rootClassPopulation
      probability i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∀ j, (∑ i, classPreparation relation rootClassPopulation
      probability i j) = 1 / (Fintype.card label : ℝ)) ∧
     (∑ i, ∑ j, classPreparation relation rootClassPopulation
      probability i j) = 1) ∧
    (∀ l, (∑ s, classInverseWeight rootClassWeight rootSectorRank
      rootClassCoefficient l s *
        classResponse rootClassCoefficient spectral s) = spectral l) ∧
    weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient *
      (weightedClassTransform rootClassWeight rootSectorRank
        rootClassCoefficient).transpose = 1 ∧
    (weightedClassTransform rootClassWeight rootSectorRank
      rootClassCoefficient).mulVec
        (fun s => Real.sqrt (rootClassWeight s) *
          classResponse rootClassCoefficient spectral s) =
      (fun l => Real.sqrt (rootSectorRank l) * spectral l) := by
  refine ⟨?_, ?_, root_class_weighted_transform_orthogonal,
    root_class_weighted_coordinates spectral⟩
  · exact class_preparation_is_uniform_joint_law relation rootClassPopulation
      probability root_class_population_positive regular_rows regular_columns
      probability_nonnegative probability_normalized
  · intro l
    exact root_class_inverse_recovers_coefficients spectral l

end Continuance.SourcePairFiltering
