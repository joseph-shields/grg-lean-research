import Continuance.SourcePairFiltering.FinitePinning
import Mathlib.Tactic

/-!
# Strict spectral factors of a positive stochastic pinning profile

The arguments here concern a finite matrix satisfying the source's
positivity and stochasticity properties. Binding that matrix and its
eigenspaces to the concrete 240-root graph is proved downstream in
`RootPinningConcrete.lean`.
-/

namespace Continuance.SourcePairFiltering

variable {label : Type*} [Fintype label] [DecidableEq label]

omit [DecidableEq label] in
/-- At a positive, nonconstant maximum, a strictly positive stochastic row
strictly lowers the vector value. -/
theorem positive_stochastic_row_strictly_lowers_maximum
    (profile : Matrix label label ℝ)
    (entry_positive : ∀ i j, 0 < profile i j)
    (row_sum : ∀ i, (∑ j, profile i j) = 1)
    (signal : label → ℝ) (maximum : label)
    (maximum_upper : ∀ j, signal j ≤ signal maximum)
    (lower_witness : ∃ j, signal j < signal maximum) :
    profile.mulVec signal maximum < signal maximum := by
  have hstrict :
      (∑ j, profile maximum j * signal j) <
        ∑ j, profile maximum j * signal maximum := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (maximum_upper j)
        (entry_positive maximum j).le
    · obtain ⟨j, hj⟩ := lower_witness
      exact ⟨j, Finset.mem_univ _,
        mul_lt_mul_of_pos_left hj (entry_positive maximum j)⟩
  calc
    profile.mulVec signal maximum =
        ∑ j, profile maximum j * signal j := by
          simp [Matrix.mulVec, dotProduct]
    _ < ∑ j, profile maximum j * signal maximum := hstrict
    _ = signal maximum := by rw [← Finset.sum_mul, row_sum]; ring

omit [DecidableEq label] in
/-- A positive nonconstant maximum rules out a unit or larger eigenvalue. -/
theorem positive_stochastic_eigenvalue_lt_one
    (profile : Matrix label label ℝ)
    (entry_positive : ∀ i j, 0 < profile i j)
    (row_sum : ∀ i, (∑ j, profile i j) = 1)
    (signal : label → ℝ) (factor : ℝ) (maximum : label)
    (maximum_upper : ∀ j, signal j ≤ signal maximum)
    (maximum_positive : 0 < signal maximum)
    (lower_witness : ∃ j, signal j < signal maximum)
    (eigen : profile.mulVec signal = factor • signal) :
    factor < 1 := by
  have h := positive_stochastic_row_strictly_lowers_maximum profile
    entry_positive row_sum signal maximum maximum_upper lower_witness
  have hvalue := congrFun eigen maximum
  simp only [Pi.smul_apply, smul_eq_mul] at hvalue
  rw [hvalue] at h
  nlinarith

omit [DecidableEq label] in
/-- Positive definiteness excludes zero and negative real eigenvalues. -/
theorem posDef_eigenvalue_pos
    (profile : Matrix label label ℝ) (positive_definite : profile.PosDef)
    (signal : label → ℝ) (signal_nonzero : signal ≠ 0)
    (factor : ℝ) (eigen : profile.mulVec signal = factor • signal) :
    0 < factor := by
  have hquadratic := positive_definite.dotProduct_mulVec_pos signal_nonzero
  have hnonpos (hfactor : factor ≤ 0) :
      (∑ i, signal i * (factor * signal i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    nlinarith [sq_nonneg (signal i)]
  rw [eigen] at hquadratic
  simp only [dotProduct, star_trivial, Pi.smul_apply, smul_eq_mul] at hquadratic
  exact lt_of_not_ge (fun h => not_le_of_gt hquadratic (hnonpos h))

omit [DecidableEq label] in
/-- A nonzero zero-sum vector has a strictly positive maximum and a
smaller entry. These are the witnesses needed for the stochastic bound. -/
theorem zero_sum_nonzero_has_positive_nonconstant_maximum [Nonempty label]
    (signal : label → ℝ) (signal_nonzero : signal ≠ 0)
    (zero_sum : (∑ i, signal i) = 0) :
    ∃ maximum : label,
      (∀ j, signal j ≤ signal maximum) ∧
      0 < signal maximum ∧
      (∃ j, signal j < signal maximum) := by
  obtain ⟨maximum, _, maximum_upper⟩ :=
    (Finset.univ : Finset label).exists_max_image signal Finset.univ_nonempty
  have upper (j : label) : signal j ≤ signal maximum :=
    maximum_upper j (Finset.mem_univ j)
  have maximum_positive : 0 < signal maximum := by
    by_contra h
    have maximum_nonpos : signal maximum ≤ 0 := le_of_not_gt h
    have nonpos (j : label) : signal j ≤ 0 :=
      (upper j).trans maximum_nonpos
    have negative : ∃ j, signal j < 0 := by
      by_contra hnegative
      push Not at hnegative
      apply signal_nonzero
      funext j
      exact le_antisymm (nonpos j) (hnegative j)
    obtain ⟨j, hj⟩ := negative
    have hsum : (∑ i, signal i) < ∑ _i : label, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact nonpos i
      · exact ⟨j, Finset.mem_univ j, hj⟩
    simp [zero_sum] at hsum
  have lower_witness : ∃ j, signal j < signal maximum := by
    by_contra h
    push Not at h
    have hsum : (∑ _i : label, (0 : ℝ)) < ∑ i, signal i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (maximum_positive.le).trans (h i)
      · exact ⟨maximum, Finset.mem_univ maximum, maximum_positive⟩
    simp [zero_sum] at hsum
  exact ⟨maximum, upper, maximum_positive, lower_witness⟩

omit [DecidableEq label] in
/-- Every real eigenvalue on a nonzero zero-sum mode of a strictly
positive stochastic positive-definite matrix lies strictly in (0,1). -/
theorem positive_stochastic_posDef_zero_sum_eigen_factor_bounds
    [Nonempty label] (profile : Matrix label label ℝ)
    (entry_positive : ∀ i j, 0 < profile i j)
    (row_sum : ∀ i, (∑ j, profile i j) = 1)
    (positive_definite : profile.PosDef)
    (signal : label → ℝ) (signal_nonzero : signal ≠ 0)
    (zero_sum : (∑ i, signal i) = 0)
    (factor : ℝ) (eigen : profile.mulVec signal = factor • signal) :
    0 < factor ∧ factor < 1 := by
  obtain ⟨maximum, upper, positive, lower⟩ :=
    zero_sum_nonzero_has_positive_nonconstant_maximum signal
      signal_nonzero zero_sum
  exact ⟨posDef_eigenvalue_pos profile positive_definite signal
    signal_nonzero factor eigen,
    positive_stochastic_eigenvalue_lt_one profile entry_positive
      row_sum signal factor maximum upper positive lower eigen⟩

omit [DecidableEq label] in
/-- The normalized squared-resolvent formula has strict factors on
each supplied nonzero zero-sum eigenmode, once the resolvent hypotheses
and that mode's eigenvector equation are established. -/
theorem pinning_profile_zero_sum_eigen_factor_bounds [Nonempty label]
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (symmetric : resolvent.transpose = resolvent)
    (entry_positive : ∀ i j, 0 < resolvent i j)
    (normalizer_positive : 0 < normalizer)
    (diagonal_constant : ∀ i,
      (resolvent * resolvent) i i = normalizer)
    (resolvent_posDef : resolvent.PosDef)
    (signal : label → ℝ) (signal_nonzero : signal ≠ 0)
    (zero_sum : (∑ i, signal i) = 0)
    (factor : ℝ)
    (eigen : (pinningProfile resolvent normalizer).mulVec signal =
      factor • signal) :
    0 < factor ∧ factor < 1 := by
  obtain ⟨_, q_positive, q_row_sum, _⟩ :=
    pinning_profile_probability_properties resolvent normalizer
      symmetric entry_positive normalizer_positive diagonal_constant
  exact positive_stochastic_posDef_zero_sum_eigen_factor_bounds
    (pinningProfile resolvent normalizer) q_positive q_row_sum
    (pinning_profile_posDef resolvent normalizer resolvent_posDef
      normalizer_positive) signal signal_nonzero zero_sum factor eigen

/-- The expansion of a profile in mutually orthogonal projectors
gives the expected eigenvector equation on each projector range. -/
theorem spectral_profile_eigen_on_projector
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (factors : sector → ℝ) (selected : sector)
    (vector : label → ℝ) :
    (spectralKernel projectors factors).mulVec
        ((projectors selected).mulVec vector) =
      factors selected • (projectors selected).mulVec vector := by
  have product :
      spectralKernel projectors factors * projectors selected =
        factors selected • projectors selected := by
    unfold spectralKernel
    rw [Matrix.sum_mul]
    simp_rw [smul_mul_assoc, orthogonal]
    simp
  rw [Matrix.mulVec_mulVec, product, Matrix.smul_mulVec]

omit [DecidableEq label] in
/-- If the zero projector is the constant averaging projector, the
range of every orthogonal nonzero sector has zero total mass. -/
theorem nonconstant_projector_range_zero_sum [Nonempty label]
    {sector : Type*} [DecidableEq sector]
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (zero_sector selected : sector)
    (different : zero_sector ≠ selected)
    (constant_projector : ∀ i j,
      projectors zero_sector i j = 1 / (Fintype.card label : ℝ))
    (vector : label → ℝ) :
    (∑ i, (projectors selected).mulVec vector i) = 0 := by
  have hzero :
      (projectors zero_sector).mulVec
          ((projectors selected).mulVec vector) = 0 := by
    rw [Matrix.mulVec_mulVec, orthogonal zero_sector selected]
    simp [different]
  obtain ⟨i⟩ := ‹Nonempty label›
  have hat := congrFun hzero i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply,
    constant_projector] at hat
  rw [← Finset.mul_sum] at hat
  have card_pos : (0 : ℝ) < Fintype.card label := by exact_mod_cast Fintype.card_pos
  have card_ne : (Fintype.card label : ℝ) ≠ 0 := ne_of_gt card_pos
  exact (mul_eq_zero.mp hat).resolve_left (one_div_ne_zero card_ne)

/-- Every nonzero finite matrix has a nonzero vector in its image;
a standard coordinate vector selects a nonzero column. -/
theorem nonzero_matrix_has_nonzero_projected_vector
    (projector : Matrix label label ℝ) (nonzero : projector ≠ 0) :
    ∃ vector : label → ℝ, projector.mulVec vector ≠ 0 := by
  have entry : ∃ i j, projector i j ≠ 0 := by
    by_contra h
    push Not at h
    apply nonzero
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := entry
  refine ⟨Pi.single j 1, ?_⟩
  intro hzero
  have hi := congrFun hzero i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hi
  exact hij hi

/-- Conditional strict sector bound for the displayed pinning expansion.
The concrete graph must still supply the expansion and nonconstant
zero-sum projector range. -/
theorem pinning_profile_projector_factor_bounds [Nonempty label]
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (symmetric : resolvent.transpose = resolvent)
    (entry_positive : ∀ i j, 0 < resolvent i j)
    (normalizer_positive : 0 < normalizer)
    (diagonal_constant : ∀ i,
      (resolvent * resolvent) i i = normalizer)
    (resolvent_posDef : resolvent.PosDef)
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (factors : sector → ℝ)
    (expansion : pinningProfile resolvent normalizer =
      spectralKernel projectors factors)
    (selected : sector) (vector : label → ℝ)
    (projected_nonzero :
      (projectors selected).mulVec vector ≠ 0)
    (projected_zero_sum :
      (∑ i, (projectors selected).mulVec vector i) = 0) :
    0 < factors selected ∧ factors selected < 1 := by
  have eigen :
      (pinningProfile resolvent normalizer).mulVec
          ((projectors selected).mulVec vector) =
        factors selected • (projectors selected).mulVec vector := by
    rw [expansion]
    exact spectral_profile_eigen_on_projector projectors orthogonal
      factors selected vector
  exact pinning_profile_zero_sum_eigen_factor_bounds resolvent
    normalizer symmetric entry_positive normalizer_positive
    diagonal_constant resolvent_posDef _ projected_nonzero
    projected_zero_sum (factors selected) eigen

/-- The constant projector identity removes the zero-sum assumption
from the strict-factor theorem for every other sector. -/
theorem pinning_profile_nonconstant_factor_bounds [Nonempty label]
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (symmetric : resolvent.transpose = resolvent)
    (entry_positive : ∀ i j, 0 < resolvent i j)
    (normalizer_positive : 0 < normalizer)
    (diagonal_constant : ∀ i,
      (resolvent * resolvent) i i = normalizer)
    (resolvent_posDef : resolvent.PosDef)
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (factors : sector → ℝ)
    (expansion : pinningProfile resolvent normalizer =
      spectralKernel projectors factors)
    (zero_sector selected : sector)
    (different : zero_sector ≠ selected)
    (constant_projector : ∀ i j,
      projectors zero_sector i j = 1 / (Fintype.card label : ℝ))
    (vector : label → ℝ)
    (projected_nonzero :
      (projectors selected).mulVec vector ≠ 0) :
    0 < factors selected ∧ factors selected < 1 := by
  exact pinning_profile_projector_factor_bounds resolvent
    normalizer symmetric entry_positive normalizer_positive
    diagonal_constant resolvent_posDef projectors orthogonal factors
    expansion selected vector projected_nonzero
    (nonconstant_projector_range_zero_sum projectors orthogonal
      zero_sector selected different constant_projector vector)

/-- A nonzero nonconstant projector supplies its own nonzero mode, so
the sector theorem needs no witness vector from the application. -/
theorem pinning_profile_nonconstant_nonzero_sector_bounds
    [Nonempty label]
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (resolvent : Matrix label label ℝ) (normalizer : ℝ)
    (symmetric : resolvent.transpose = resolvent)
    (entry_positive : ∀ i j, 0 < resolvent i j)
    (normalizer_positive : 0 < normalizer)
    (diagonal_constant : ∀ i,
      (resolvent * resolvent) i i = normalizer)
    (resolvent_posDef : resolvent.PosDef)
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (factors : sector → ℝ)
    (expansion : pinningProfile resolvent normalizer =
      spectralKernel projectors factors)
    (zero_sector selected : sector)
    (different : zero_sector ≠ selected)
    (constant_projector : ∀ i j,
      projectors zero_sector i j = 1 / (Fintype.card label : ℝ))
    (selected_nonzero : projectors selected ≠ 0) :
    0 < factors selected ∧ factors selected < 1 := by
  obtain ⟨vector, projected_nonzero⟩ :=
    nonzero_matrix_has_nonzero_projected_vector
      (projectors selected) selected_nonzero
  exact pinning_profile_nonconstant_factor_bounds resolvent
    normalizer symmetric entry_positive normalizer_positive
    diagonal_constant resolvent_posDef projectors orthogonal factors
    expansion zero_sector selected different constant_projector
    vector projected_nonzero

end Continuance.SourcePairFiltering
