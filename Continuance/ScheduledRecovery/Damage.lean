import Continuance.ScheduledRecovery.OptimalCharacterization

/-!
# Substitutions and labelled erasures

PUB02 Theorem 5.3. A damaged record retains its acquisition labels. An
erasure mask is an explicit finite set of those labels; substitutions are
counted only outside that mask.
-/

namespace Continuance.ScheduledRecovery

open Matrix

/-- Positions where two complete labelled words differ. -/
def differingPositions {Index Symbol : Type*} [Fintype Index] [DecidableEq Symbol]
    (left right : Index → Symbol) : Finset Index :=
  Finset.univ.filter (fun index => left index ≠ right index)

/-- Non-erased positions where a received word disagrees with a candidate. -/
def substitutionPositions {Index Symbol : Type*} [Fintype Index] [DecidableEq Index] [DecidableEq Symbol]
    (erased : Finset Index) (received candidate : Index → Symbol) : Finset Index :=
  Finset.univ.filter (fun index => index ∉ erased ∧ received index ≠ candidate index)

/-- A candidate fits the received word within a substitution budget. -/
def fitsDamagedRecord {Index Symbol : Type*} [Fintype Index] [DecidableEq Index] [DecidableEq Symbol]
    (erased : Finset Index) (budget : ℕ) (received candidate : Index → Symbol) : Prop :=
  (substitutionPositions erased received candidate).card ≤ budget

/-- A pair of candidates fitting one damaged record cannot differ too often. -/
theorem differing_positions_le_damage {Index Symbol : Type*} [Fintype Index]
    [DecidableEq Index] [DecidableEq Symbol]
    (left right received : Index → Symbol) (erased : Finset Index)
    (budget : ℕ) (left_fits : fitsDamagedRecord erased budget received left)
    (right_fits : fitsDamagedRecord erased budget received right) :
    (differingPositions left right).card ≤ 2 * budget + erased.card := by
  classical
  let left_errors := substitutionPositions erased received left
  let right_errors := substitutionPositions erased received right
  have covered : differingPositions left right ⊆ erased ∪ left_errors ∪ right_errors := by
    intro index differs
    by_cases is_erased : index ∈ erased
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl is_erased)))
    have different : left index ≠ right index := (Finset.mem_filter.mp differs).2
    by_cases left_wrong : received index ≠ left index
    · have member : index ∈ left_errors := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨is_erased, left_wrong⟩⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr member)))
    · have right_wrong : received index ≠ right index := by
        intro same_right
        exact different ((not_ne_iff.mp left_wrong).symm.trans same_right)
      have member : index ∈ right_errors := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨is_erased, right_wrong⟩⟩
      exact Finset.mem_union.mpr (Or.inr member)
  have covered_card := Finset.card_le_card covered
  have first_union := Finset.card_union_le erased left_errors
  have second_union := Finset.card_union_le (erased ∪ left_errors) right_errors
  dsimp [fitsDamagedRecord] at left_fits right_fits
  dsimp [left_errors, right_errors] at *
  omega

/-- If the budgets cover the differences, two words share an allowed damaged record. -/
theorem exists_ambiguous_damaged_record {Index Symbol : Type*} [Fintype Index]
    [DecidableEq Index] [DecidableEq Symbol] (left right : Index → Symbol)
    (budget erasureCount : ℕ) (erasure_admitted : erasureCount ≤ Fintype.card Index)
    (enough_damage : (differingPositions left right).card ≤ 2 * budget + erasureCount) :
    ∃ erased : Finset Index, erased.card = erasureCount ∧
      ∃ received : Index → Symbol,
        fitsDamagedRecord erased budget received left ∧
          fitsDamagedRecord erased budget received right := by
  classical
  let differences := differingPositions left right
  obtain ⟨erased, erased_card, remaining_bound⟩ :
      ∃ erased : Finset Index, erased.card = erasureCount ∧
        (differences \ erased).card ≤ 2 * budget := by
    by_cases few_differences : differences.card ≤ erasureCount
    · obtain ⟨erased, contains, card⟩ :=
        Finset.exists_superset_card_eq few_differences erasure_admitted
      refine ⟨erased, card, ?_⟩
      rw [Finset.sdiff_eq_empty_iff_subset.mpr contains]
      simp
    · have count_le : erasureCount ≤ differences.card := by omega
      obtain ⟨erased, subset, card⟩ := Finset.exists_subset_card_eq count_le
      refine ⟨erased, card, ?_⟩
      rw [Finset.card_sdiff_of_subset subset, card]
      change differences.card ≤ 2 * budget + erasureCount at enough_damage
      omega
  let remaining := differences \ erased
  let firstCount := min budget remaining.card
  obtain ⟨firstPart, first_subset, first_card⟩ :
      ∃ firstPart : Finset Index, firstPart ⊆ remaining ∧ firstPart.card = firstCount :=
    Finset.exists_subset_card_eq (Nat.min_le_right _ _)
  let received : Index → Symbol := fun index => if index ∈ firstPart then left index else right index
  have first_not_erased : ∀ index ∈ firstPart, index ∉ erased := by
    intro index member
    exact (Finset.mem_sdiff.mp (first_subset member)).2
  have right_errors_subset : substitutionPositions erased received right ⊆ firstPart := by
    intro index member
    have wrong := (Finset.mem_filter.mp member).2.2
    by_contra not_first
    exact wrong (by simp [received, not_first])
  have left_errors_subset : substitutionPositions erased received left ⊆ remaining \ firstPart := by
    intro index member
    obtain ⟨_, not_erased, wrong⟩ := Finset.mem_filter.mp member
    have not_first : index ∉ firstPart := by
      intro first_member
      exact wrong (by simp [received, first_member])
    have different : left index ≠ right index := by
      intro same
      apply wrong
      simp [received, not_first, same]
    have in_differences : index ∈ differences :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, different⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨in_differences, not_erased⟩, not_first⟩
  have first_card_bound : firstPart.card ≤ budget := by
    rw [first_card]
    exact Nat.min_le_left _ _
  have second_card_bound : (remaining \ firstPart).card ≤ budget := by
    rw [Finset.card_sdiff_of_subset first_subset, first_card]
    have remaining_card := remaining_bound
    change remaining.card ≤ 2 * budget at remaining_card
    by_cases small : remaining.card ≤ budget
    · simp [firstCount, Nat.min_eq_right small]
    · have cap : min budget remaining.card = budget := Nat.min_eq_left (by omega)
      change remaining.card - min budget remaining.card ≤ budget
      rw [cap]
      omega
  refine ⟨erased, erased_card, received, ?_, ?_⟩
  · exact (Finset.card_le_card left_errors_subset).trans second_card_bound
  · exact (Finset.card_le_card right_errors_subset).trans first_card_bound

/-- The actual two-register record at the labelled acquisition times. -/
def sampledRecord {Index : Type*} {modulus : ℕ} (coefficient : ℕ)
    (times : Index → ℕ) (state : Fin 2 → ZMod modulus) : Index → ZMod modulus :=
  scheduledSamplingMatrix (coefficient : ZMod modulus) times *ᵥ state

/-- For residue words, Hamming disagreement equals nonzero difference support. -/
theorem differing_positions_eq_support_weight {Index : Type*} [Fintype Index]
    {modulus : ℕ} (left right : Index → ZMod modulus) :
    (differingPositions left right).card = supportWeight (left - right) := by
  unfold differingPositions supportWeight outputSupport
  congr 1
  ext index
  simp [sub_ne_zero]

/-- Every distinct pair has distance at least the proved state minimum. -/
theorem state_distance_le_pair {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ)
    (left right : Fin 2 → ZMod modulus) (distinct : left ≠ right) :
    scheduleStateDistance modulus coefficient times ≤
      (differingPositions (sampledRecord coefficient times left)
        (sampledRecord coefficient times right)).card := by
  rw [differing_positions_eq_support_weight]
  apply Nat.sInf_le
  exact ⟨left, right, distinct, rfl⟩

/-- Some distinct initial states attain the actual complete-record distance. -/
theorem exists_states_attaining_distance {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ)
    (admitted : 2 ≤ modulus) :
    ∃ left right : Fin 2 → ZMod modulus, left ≠ right ∧
      (differingPositions (sampledRecord coefficient times left)
        (sampledRecord coefficient times right)).card =
          scheduleStateDistance modulus coefficient times := by
  let matrix := scheduledSamplingMatrix (coefficient : ZMod modulus) times
  have domain : (recordSeparationWeights matrix).Nonempty := by
    rw [record_separation_weights_eq]
    exact composite_support_weights_nonempty matrix admitted
  have member : scheduleStateDistance modulus coefficient times ∈
      recordSeparationWeights matrix := by
    change sInf (recordSeparationWeights matrix) ∈ recordSeparationWeights matrix
    exact Nat.sInf_mem domain
  obtain ⟨left, right, distinct, weight⟩ := member
  refine ⟨left, right, distinct, ?_⟩
  rw [differing_positions_eq_support_weight]
  exact weight

/-- Every allowed damaged record identifies at most one original state. -/
def uniformStateRecovery {Index : Type*} [Fintype Index] [DecidableEq Index] {modulus : ℕ}
    (coefficient : ℕ) (times : Index → ℕ) (budget erasureCount : ℕ) : Prop :=
  ∀ left right : Fin 2 → ZMod modulus, left ≠ right →
    ∀ erased : Finset Index, erased.card = erasureCount →
      ∀ received : Index → ZMod modulus,
        ¬(fitsDamagedRecord erased budget received (sampledRecord coefficient times left) ∧
          fitsDamagedRecord erased budget received (sampledRecord coefficient times right))

/-- A received word arising from an actual state has exactly one fitting state. -/
theorem unique_state_from_allowed_record {Index : Type*} [Fintype Index]
    [DecidableEq Index] {modulus : ℕ} (coefficient : ℕ) (times : Index → ℕ)
    (budget erasureCount : ℕ)
    (unique : uniformStateRecovery (modulus := modulus) coefficient times budget erasureCount)
    (actual : Fin 2 → ZMod modulus) (erased : Finset Index)
    (erased_size : erased.card = erasureCount) (received : Index → ZMod modulus)
    (allowed : fitsDamagedRecord erased budget received (sampledRecord coefficient times actual)) :
    ∃! state : Fin 2 → ZMod modulus,
      fitsDamagedRecord erased budget received (sampledRecord coefficient times state) := by
  refine ⟨actual, allowed, ?_⟩
  intro candidate candidate_fits
  by_contra different
  exact (unique actual candidate (Ne.symm different) erased erased_size received)
    ⟨allowed, candidate_fits⟩

/-- Exact unique-state recovery threshold under substitutions and labelled erasures. -/
theorem uniform_state_recovery_iff_distance {Index : Type*} [Fintype Index]
    [Nonempty Index] [DecidableEq Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (budget erasureCount : ℕ)
    (admitted : 2 ≤ modulus) (erasure_admitted : erasureCount ≤ Fintype.card Index) :
    uniformStateRecovery (modulus := modulus) coefficient times budget erasureCount ↔
      2 * budget + erasureCount < scheduleStateDistance modulus coefficient times := by
  classical
  constructor
  · intro unique
    by_contra not_less
    have enough : scheduleStateDistance modulus coefficient times ≤
        2 * budget + erasureCount := Nat.le_of_not_gt not_less
    obtain ⟨left, right, distinct, attained⟩ :=
      exists_states_attaining_distance modulus coefficient times admitted
    obtain ⟨erased, erased_size, received, left_fits, right_fits⟩ :=
      exists_ambiguous_damaged_record
        (sampledRecord coefficient times left) (sampledRecord coefficient times right)
        budget erasureCount erasure_admitted (by rw [attained]; exact enough)
    exact (unique left right distinct erased erased_size received) ⟨left_fits, right_fits⟩
  · intro threshold left right distinct erased erased_size received both_fit
    have lower := state_distance_le_pair modulus coefficient times left right distinct
    have upper := differing_positions_le_damage
      (sampledRecord coefficient times left) (sampledRecord coefficient times right)
      received erased budget both_fit.1 both_fit.2
    rw [erased_size] at upper
    omega

/-- Identical records from distinct states prevent recovery even without damage. -/
theorem zero_distance_no_uniform_recovery {Index : Type*} [Fintype Index]
    [Nonempty Index] [DecidableEq Index] (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (admitted : 2 ≤ modulus)
    (zero_distance : scheduleStateDistance modulus coefficient times = 0) :
    ¬uniformStateRecovery (modulus := modulus) coefficient times 0 0 := by
  rw [uniform_state_recovery_iff_distance modulus coefficient times 0 0 admitted
    (by omega : 0 ≤ Fintype.card Index), zero_distance]
  omega

end Continuance.ScheduledRecovery
