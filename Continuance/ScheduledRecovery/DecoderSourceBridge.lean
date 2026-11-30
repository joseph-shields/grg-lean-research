import Continuance.ScheduledRecovery.DecoderLoop
import Continuance.ScheduledRecovery.FastDoubling

/-!
# PUB02 typed decoder row and observation bridge

The supplied `decode` forms rows with `row(t,q,kappa)`, zips them with the
normalised observations in their original order, and only then enumerates
states. The inputs here are already validated finite lists and canonical
residues. Arbitrary Python object and exception semantics are separate.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean Matrix

/-- The exact source `row` expression after the proved fast-doubling loop. -/
def sourceDecoderRow (modulus coefficient time : ℕ) [NeZero modulus] :
    ZMod modulus × ZMod modulus :=
  let pair := fastPairBits (coefficient : ZMod modulus) (sourceBinaryBits time)
  (pair.2 - coefficient * pair.1, pair.1)

/-- The source row equals the first sensor row of the matrix power. -/
theorem source_decoder_row_eq_matrix_row (modulus coefficient time : ℕ)
    [NeZero modulus] :
    sourceDecoderRow modulus coefficient time =
      ((updateMatrix (coefficient : ZMod modulus) ^ time) 0 0,
       (updateMatrix (coefficient : ZMod modulus) ^ time) 0 1) := by
  rw [sourceDecoderRow, fast_pair_source_bits_correct]
  cases time with
  | zero => simp
  | succ time =>
      rw [update_matrix_power]
      simp [coefficient_step]

/-- Applying the computed row to a state gives its actual scheduled reading. -/
theorem source_decoder_row_reading {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) [NeZero modulus]
    (times : Index → ℕ) (state : Fin 2 → ZMod modulus) (index : Index) :
    (sourceDecoderRow modulus coefficient (times index)).1 * state 0 +
      (sourceDecoderRow modulus coefficient (times index)).2 * state 1 =
        sampledRecord coefficient times state index := by
  rw [source_decoder_row_eq_matrix_row]
  simp [sampledRecord, scheduledSamplingMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two equal-length source lists zip position by position. -/
theorem zip_ofFn {A B : Type*} (length : ℕ)
    (left : Fin length → A) (right : Fin length → B) :
    (List.ofFn left).zip (List.ofFn right) =
      List.ofFn (fun index => (left index, right index)) := by
  induction length with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      simp only [List.zip_cons_cons]
      congr 1
      exact ih (fun index => left index.succ) (fun index => right index.succ)

/-- Counted flags from the source's already built row and observation lists. -/
def sourceDecoderFlagsFromRows {modulus : ℕ}
    (rows : List (ZMod modulus × ZMod modulus))
    (values : List (Option (ZMod modulus)))
    (state : Fin 2 → ZMod modulus) : List Bool :=
  (rows.zip values).map fun entry =>
    match entry.2 with
    | none => false
    | some value => decide
        (entry.1.1 * state 0 + entry.1.2 * state 1 ≠ value)

/-- Source row and observation lists, zipped before counting disagreements. -/
def sourceDecoderFlags (modulus coefficient : ℕ) [NeZero modulus]
    {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (state : Fin 2 → ZMod modulus) : List Bool :=
  sourceDecoderFlagsFromRows
    ((List.ofFn times).map (fun time => sourceDecoderRow modulus coefficient time))
    (List.ofFn observed) state

/-- The source `zip` flags are the actual labelled-record disagreements. -/
theorem source_decoder_flags_eq (modulus coefficient : ℕ) [NeZero modulus]
    {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (state : Fin 2 → ZMod modulus) :
    sourceDecoderFlags modulus coefficient times observed state =
      List.ofFn (fun index =>
        match observed index with
        | none => false
        | some value => decide (sampledRecord coefficient times state index ≠ value)) := by
  simp only [sourceDecoderFlags, sourceDecoderFlagsFromRows, List.map_ofFn, zip_ofFn]
  congr 1
  funext index
  cases h : observed index with
  | none => simp [Function.comp_apply, h]
  | some value =>
      simp [Function.comp_apply, h, source_decoder_row_reading]

/-- Erasure labels in the normalised source observation list. -/
def sourceErased {length modulus : ℕ}
    (observed : Fin length → Option (ZMod modulus)) : Finset (Fin length) :=
  Finset.univ.filter (fun index => observed index = none)

/-- Any placeholder is ignored at an erased position. -/
def sourceReceived {length modulus : ℕ}
    (observed : Fin length → Option (ZMod modulus)) : Fin length → ZMod modulus :=
  fun index => (observed index).getD 0

/-- The zipped source flags are the exact visible-disagreement flags. -/
theorem source_decoder_flags_damage_map (modulus coefficient : ℕ)
    [NeZero modulus] {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (state : Fin 2 → ZMod modulus) :
    sourceDecoderFlags modulus coefficient times observed state =
      (List.finRange length).map (fun index =>
        decide (index ∉ sourceErased observed ∧
          sourceReceived observed index ≠ sampledRecord coefficient times state index)) := by
  rw [source_decoder_flags_eq, List.ofFn_eq_map]
  congr 1
  funext index
  cases h : observed index with
  | none => simp [sourceErased, sourceReceived, h]
  | some value => simp [sourceErased, sourceReceived, h, eq_comm]

/-- The source's full mismatch count is the mathematical substitution count. -/
theorem source_decoder_mismatch_count (modulus coefficient : ℕ)
    [NeZero modulus] {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (state : Fin 2 → ZMod modulus) :
    mismatchCount (sourceDecoderFlags modulus coefficient times observed state) =
      (substitutionPositions (sourceErased observed) (sourceReceived observed)
        (sampledRecord coefficient times state)).card := by
  rw [source_decoder_flags_damage_map, mismatchCount_map]
  let wrong : Fin length → Bool := fun index =>
    decide (index ∉ sourceErased observed ∧
      sourceReceived observed index ≠ sampledRecord coefficient times state index)
  have nodup : ((List.finRange length).filter wrong).Nodup :=
    (List.nodup_finRange length).filter wrong
  have same_set : ((List.finRange length).filter wrong).toFinset =
      substitutionPositions (sourceErased observed) (sourceReceived observed)
        (sampledRecord coefficient times state) := by
    ext index
    simp [wrong, substitutionPositions]
  rw [← same_set, List.toFinset_card_of_nodup nodup]

/-- Canonical source coordinates correspond exactly to modular initial states. -/
def sourcePairEquiv (modulus : ℕ) [NeZero modulus] :
    (Fin modulus × Fin modulus) ≃ (Fin 2 → ZMod modulus) where
  toFun pair := ![(ZMod.finEquiv modulus) pair.1,
                  (ZMod.finEquiv modulus) pair.2]
  invFun state := ((ZMod.finEquiv modulus).symm (state 0),
                   (ZMod.finEquiv modulus).symm (state 1))
  left_inv pair := by
    apply Prod.ext <;> simp
  right_inv state := by
    funext index
    fin_cases index <;> simp

/-- Python's nested `for a in range(q); for f in range(q)` order. -/
def sourceStateList (modulus : ℕ) [NeZero modulus] :
    List (Fin 2 → ZMod modulus) :=
  ((List.finRange modulus).product (List.finRange modulus)).map
    (sourcePairEquiv modulus)

/-- The nested source loops visit each canonical modular state once. -/
theorem source_state_list_nodup (modulus : ℕ) [NeZero modulus] :
    (sourceStateList modulus).Nodup := by
  apply List.Nodup.map (sourcePairEquiv modulus).injective
  exact (List.nodup_finRange modulus).product (List.nodup_finRange modulus)

/-- Every modular initial state appears in the nested source loops. -/
theorem source_state_list_complete (modulus : ℕ) [NeZero modulus]
    (state : Fin 2 → ZMod modulus) : state ∈ sourceStateList modulus := by
  obtain ⟨pair, rfl⟩ := (sourcePairEquiv modulus).surjective state
  simp [sourceStateList]
  exact List.mem_product.mpr ⟨by simp, by simp⟩

/-- The explicit nested enumeration is a permutation of the finite state set. -/
theorem source_state_list_perm_univ (modulus : ℕ) [NeZero modulus] :
    (sourceStateList modulus).Perm
      (Finset.univ : Finset (Fin 2 → ZMod modulus)).toList := by
  classical
  apply (List.perm_ext_iff_of_nodup (source_state_list_nodup modulus)
    (Finset.nodup_toList _)).mpr
  intro state
  simp [source_state_list_complete]

/-- Typed version of the decoder after successful input validation and cap. -/
def sourceDecoderScan (modulus coefficient : ℕ) [NeZero modulus]
    {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus)) (budget : ℕ) :
    FiniteDecodeResult (Fin 2 → ZMod modulus) :=
  let rows := (List.ofFn times).map (fun time => sourceDecoderRow modulus coefficient time)
  let values := List.ofFn observed
  scanCandidates
    (fun state => decide (countUntilExceeded budget 0
      (sourceDecoderFlagsFromRows rows values state) ≤ budget))
    none (sourceStateList modulus)

/-- The row/zip search has exactly the labelled damage-decoder outcomes. -/
theorem source_decoder_scan_eq_damage (modulus coefficient : ℕ)
    [NeZero modulus] {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus)) (budget : ℕ) :
    sourceDecoderScan modulus coefficient times observed budget =
      finiteDamageDecode modulus coefficient times (sourceErased observed)
        (sourceReceived observed) budget := by
  classical
  unfold sourceDecoderScan
  rw [scanCandidates_perm _ (source_state_list_perm_univ modulus)]
  rw [boundedScan_eq_finiteDecode]
  unfold finiteDamageDecode
  congr 1
  funext state
  change decide (mismatchCount
      (sourceDecoderFlags modulus coefficient times observed state) ≤ budget) =
    decide (fitsDamagedRecord (sourceErased observed) budget
      (sourceReceived observed) (sampledRecord coefficient times state))
  rw [source_decoder_mismatch_count]
  by_cases h : (substitutionPositions (sourceErased observed)
      (sourceReceived observed) (sampledRecord coefficient times state)).card ≤ budget
  · simp [fitsDamagedRecord, h]
  · simp [fitsDamagedRecord, h]

/-- The source's pre-search work-cap decision on validated typed inputs. -/
inductive CappedDecodeResult (State : Type*) where
  | workLimit
  | decision (result : FiniteDecodeResult State)
deriving DecidableEq

/-- Reject over-cap requests before constructing rows or scanning states. -/
def sourceCappedDecoder (modulus coefficient : ℕ) [NeZero modulus]
    {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (budget maxStates : ℕ) :
    CappedDecodeResult (Fin 2 → ZMod modulus) :=
  if modulus * modulus > maxStates then .workLimit
  else .decision (sourceDecoderScan modulus coefficient times observed budget)

/-- Any cap below the state count refuses the search. -/
theorem source_capped_decoder_refuses (modulus coefficient : ℕ)
    [NeZero modulus] {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (budget maxStates : ℕ) (small : maxStates < modulus * modulus) :
    sourceCappedDecoder modulus coefficient times observed budget maxStates =
      .workLimit := by
  simp [sourceCappedDecoder, small]

/-- At and above the state count, the cap preserves the proved outcome. -/
theorem source_capped_decoder_decides (modulus coefficient : ℕ)
    [NeZero modulus] {length : ℕ} (times : Fin length → ℕ)
    (observed : Fin length → Option (ZMod modulus))
    (budget maxStates : ℕ) (enough : modulus * modulus ≤ maxStates) :
    sourceCappedDecoder modulus coefficient times observed budget maxStates =
      .decision (finiteDamageDecode modulus coefficient times
        (sourceErased observed) (sourceReceived observed) budget) := by
  simp [sourceCappedDecoder, Nat.not_lt.mpr enough, source_decoder_scan_eq_damage]

end Continuance.ScheduledRecovery
