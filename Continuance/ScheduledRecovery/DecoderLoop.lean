import Continuance.ScheduledRecovery.DecoderContract

/-!
# PUB02 decoder search loops

The supplied `decode` counts visible mismatches until its budget is exceeded,
then scans canonical states until a second fitting state is found. These pure
finite-list loops model those two early exits on typed, validated inputs.
Python input coercion, exceptions and runtime behaviour remain separate.
-/

namespace Continuance.ScheduledRecovery

/-- Full mismatch count for a finite list of visible-disagreement flags. -/
def mismatchCount : List Bool → ℕ
  | [] => 0
  | flag :: rest => (if flag then 1 else 0) + mismatchCount rest

/-- Stop counting as soon as the budget has already been exceeded. -/
def countUntilExceeded (budget : ℕ) : ℕ → List Bool → ℕ
  | seen, [] => seen
  | seen, flag :: rest =>
      let next := seen + if flag then 1 else 0
      if budget < next then next else countUntilExceeded budget next rest

/-- Early exit preserves precisely the decision needed by the decoder. -/
theorem countUntilExceeded_le_iff (budget seen : ℕ) (flags : List Bool) :
    countUntilExceeded budget seen flags ≤ budget ↔
      seen + mismatchCount flags ≤ budget := by
  induction flags generalizing seen with
  | nil => simp [countUntilExceeded, mismatchCount]
  | cons flag rest ih =>
      cases flag
      · by_cases exceeded : budget < seen
        · simp [countUntilExceeded, mismatchCount, exceeded]
          omega
        · simpa [countUntilExceeded, mismatchCount, exceeded] using ih seen
      · by_cases exceeded : budget < seen + 1
        · simp [countUntilExceeded, mismatchCount, exceeded]
          omega
        · simpa [countUntilExceeded, mismatchCount, exceeded, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using ih (seen + 1)

/-- Counting mismatch flags is the length of the selected positions. -/
theorem mismatchCount_map {Index : Type*} (indices : List Index)
    (wrong : Index → Bool) :
    mismatchCount (indices.map wrong) = (indices.filter wrong).length := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      cases h : wrong index <;> simp [mismatchCount, h, ih]
      omega

/-- Boolean flags computed from labelled positions count exactly the substitutions. -/
theorem mismatchCount_damage_flags {Index Symbol : Type*} [Fintype Index]
    [DecidableEq Index] [DecidableEq Symbol] (erased : Finset Index)
    (received candidate : Index → Symbol) :
    mismatchCount ((Finset.univ : Finset Index).toList.map
      (fun index => decide (index ∉ erased ∧ received index ≠ candidate index))) =
      (substitutionPositions erased received candidate).card := by
  classical
  let wrong : Index → Bool := fun index =>
    decide (index ∉ erased ∧ received index ≠ candidate index)
  rw [mismatchCount_map]
  have filtered_nodup : ((Finset.univ : Finset Index).toList.filter wrong).Nodup :=
    (Finset.nodup_toList _).filter wrong
  have same_set : ((Finset.univ : Finset Index).toList.filter wrong).toFinset =
      substitutionPositions erased received candidate := by
    ext index
    simp [wrong, substitutionPositions]
  rw [← same_set, List.toFinset_card_of_nodup filtered_nodup]

/-- Source-shaped outer scan: a first fit is saved; a second ends the search. -/
def scanCandidates {State : Type*} (fits : State → Bool) :
    Option State → List State → FiniteDecodeResult State
  | none, [] => .inconsistent
  | some state, [] => .unique state
  | saved, candidate :: rest =>
      if fits candidate then
        match saved with
        | none => scanCandidates fits (some candidate) rest
        | some _ => .ambiguous
      else scanCandidates fits saved rest

/-- With one saved fit, any later fit makes the record ambiguous. -/
theorem scanCandidates_some {State : Type*} (fits : State → Bool)
    (saved : State) (candidates : List State) :
    scanCandidates fits (some saved) candidates =
      if (candidates.filter fits).isEmpty then .unique saved else .ambiguous := by
  induction candidates with
  | nil => simp [scanCandidates]
  | cons candidate rest ih =>
      cases h : fits candidate <;> simp [scanCandidates, h, ih]

/-- From no saved fit, the scan classifies the complete filtered list. -/
theorem scanCandidates_none {State : Type*} (fits : State → Bool)
    (candidates : List State) :
    scanCandidates fits none candidates =
      match candidates.filter fits with
      | [] => .inconsistent
      | [state] => .unique state
      | _ :: _ :: _ => .ambiguous := by
  induction candidates with
  | nil => simp [scanCandidates]
  | cons candidate rest ih =>
      cases h : fits candidate
      · simpa [scanCandidates, h] using ih
      · simp only [scanCandidates, h, ↓reduceIte, List.filter_cons]
        rw [scanCandidates_some]
        cases rest.filter fits with
        | nil => simp
        | cons second tail => simp

/-- Classify a list after the candidate scan has identified its fits. -/
private def classifyList {State : Type*} : List State → FiniteDecodeResult State
  | [] => .inconsistent
  | [state] => .unique state
  | _ :: _ :: _ => .ambiguous

/-- List classification does not depend on the order of distinct candidates. -/
private theorem classify_perm {State : Type*} {left right : List State}
    (perm : left.Perm right) : classifyList left = classifyList right := by
  cases left with
  | nil =>
      have : right = [] := (List.Perm.nil_eq perm).symm
      subst right
      rfl
  | cons first tail =>
      cases tail with
      | nil =>
          have : right = [first] := perm.symm.eq_singleton
          subst right
          rfl
      | cons second rest =>
          cases right with
          | nil => simp at perm
          | cons next remaining =>
              cases remaining with
              | nil => simp at perm
              | cons _ _ => rfl

/-- Reordering a complete candidate scan does not change its outcome. -/
theorem scanCandidates_perm {State : Type*} (fits : State → Bool)
    {left right : List State} (perm : left.Perm right) :
    scanCandidates fits none left = scanCandidates fits none right := by
  rw [scanCandidates_none, scanCandidates_none]
  exact classify_perm (perm.filter fits)

/-- Scanning every canonical state gives the existing finite decoder result. -/
theorem scanCandidates_eq_finiteDecode {State : Type*} [Fintype State]
    [DecidableEq State] (fits : State → Bool) :
    scanCandidates fits none (Finset.univ : Finset State).toList =
      finiteDecode fits := by
  classical
  rw [scanCandidates_none]
  have same_members : ∀ state : State,
      state ∈ (Finset.univ : Finset State).toList.filter fits ↔
        state ∈ (fittingStates fits).toList := by
    intro state
    simp [fittingStates]
  have left_nodup : ((Finset.univ : Finset State).toList.filter fits).Nodup :=
    (Finset.nodup_toList _).filter fits
  have right_nodup : (fittingStates fits).toList.Nodup := Finset.nodup_toList _
  have perm : ((Finset.univ : Finset State).toList.filter fits).Perm
      (fittingStates fits).toList :=
    (List.perm_ext_iff_of_nodup left_nodup right_nodup).mpr same_members
  change classifyList ((Finset.univ : Finset State).toList.filter fits) =
    classifyList (fittingStates fits).toList
  exact classify_perm perm

/-- Both early exits together preserve the full finite-list mismatch decision. -/
theorem boundedScan_eq_finiteDecode {State : Type*} [Fintype State]
    [DecidableEq State] (flags : State → List Bool) (budget : ℕ) :
    scanCandidates
        (fun state => decide (countUntilExceeded budget 0 (flags state) ≤ budget))
        none (Finset.univ : Finset State).toList =
      finiteDecode (fun state => decide (mismatchCount (flags state) ≤ budget)) := by
  have same_fit :
      (fun state => decide (countUntilExceeded budget 0 (flags state) ≤ budget)) =
        (fun state => decide (mismatchCount (flags state) ≤ budget)) := by
    funext state
    simp [countUntilExceeded_le_iff]
  rw [same_fit, scanCandidates_eq_finiteDecode]

/-- The typed source-shaped loops agree with the actual labelled damage decoder. -/
theorem boundedDamageScan_eq_finiteDamageDecode {Index : Type*}
    [Fintype Index] [DecidableEq Index] (modulus coefficient : ℕ)
    [NeZero modulus] (times : Index → ℕ) (erased : Finset Index)
    (received : Index → ZMod modulus) (budget : ℕ) :
    scanCandidates
        (fun state : Fin 2 → ZMod modulus =>
          decide (countUntilExceeded budget 0
            ((Finset.univ : Finset Index).toList.map (fun index =>
              decide (index ∉ erased ∧
                received index ≠ sampledRecord coefficient times state index))) ≤ budget))
        none (Finset.univ : Finset (Fin 2 → ZMod modulus)).toList =
      finiteDamageDecode modulus coefficient times erased received budget := by
  classical
  rw [boundedScan_eq_finiteDecode]
  unfold finiteDamageDecode
  congr 1
  funext state
  rw [mismatchCount_damage_flags]
  by_cases h : (substitutionPositions erased received
      (sampledRecord coefficient times state)).card ≤ budget
  · simp [fitsDamagedRecord, h]
  · simp [fitsDamagedRecord, h]

end Continuance.ScheduledRecovery
