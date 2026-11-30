import Continuance.ScheduledRecovery.Fibres
import Mathlib.Data.List.Sort

/-!
# Labelled acquisition order

The supplied `recover_exact` routine sorts zipped `(time, value)` pairs to
choose its first acquisition and later replays the candidate against the
original time order. Exact record fitting depends on the labelled pairs,
not their list order.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean

/-- The scalar reading at one labelled acquisition time. -/
def readingAt {R : Type*} [CommRing R] (coefficient : R)
    (state : R × R) (time : ℕ) : R :=
  ((advance coefficient)^[time] state).1

/-- A candidate fits every supplied `(time, value)` pair exactly. -/
def fitsLabelledRecord {R : Type*} [CommRing R] (coefficient : R)
    (state : R × R) (entries : List (ℕ × R)) : Prop :=
  ∀ entry ∈ entries, readingAt coefficient state entry.1 = entry.2

/-- Reordering complete labelled pairs preserves exact consistency. -/
theorem fits_labelled_record_perm {R : Type*} [CommRing R]
    (coefficient : R) (state : R × R) {entries sorted : List (ℕ × R)}
    (permutation : entries.Perm sorted) :
    fitsLabelledRecord coefficient state entries ↔
      fitsLabelledRecord coefficient state sorted := by
  constructor
  · intro fits entry member
    exact fits entry (permutation.mem_iff.mpr member)
  · intro fits entry member
    exact fits entry (permutation.mem_iff.mp member)

/-- A sort of the zipped time/value pairs leaves the fitting predicate
unchanged. Python sorts whole pairs in this position, retaining each label. -/
theorem fits_labelled_record_mergeSort {R : Type*} [CommRing R]
    (coefficient : R) (state : R × R) (entries : List (ℕ × R)) :
    fitsLabelledRecord coefficient state
      (entries.mergeSort (fun left right => left.1 ≤ right.1)) ↔
        fitsLabelledRecord coefficient state entries := by
  exact (fits_labelled_record_perm coefficient state
    (List.mergeSort_perm entries (fun left right => left.1 ≤ right.1)))

/-- For equal-length inputs, checking all zipped labelled pairs is exactly
checking the emitted readings in the caller's original acquisition order. -/
theorem fits_labelled_record_zip_iff {R : Type*} [CommRing R]
    (coefficient : R) (state : R × R)
    (times : List ℕ) (values : List R) (lengths : times.length = values.length) :
    fitsLabelledRecord coefficient state (times.zip values) ↔
      times.map (readingAt coefficient state) = values := by
  induction times generalizing values with
  | nil =>
      cases values with
      | nil => simp [fitsLabelledRecord]
      | cons value rest => simp at lengths
  | cons time rest induction_hypothesis =>
      cases values with
      | nil => simp at lengths
      | cons value other =>
          have restLengths : rest.length = other.length := by simpa using lengths
          simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
          simp only [fitsLabelledRecord, List.mem_cons, forall_eq_or_imp]
          constructor
          · intro fits
            exact ⟨fits.1, (induction_hypothesis other restLengths).mp fits.2⟩
          · intro equal
            exact ⟨equal.1, (induction_hypothesis other restLengths).mpr equal.2⟩

/-- Sorting the zipped pairs for reconstruction and replaying in the caller's
original order are equivalent exact consistency tests. -/
theorem sorted_labelled_record_iff_original_replay {R : Type*} [CommRing R]
    (coefficient : R) (state : R × R)
    (times : List ℕ) (values : List R) (lengths : times.length = values.length) :
    fitsLabelledRecord coefficient state
      ((times.zip values).mergeSort (fun left right => left.1 ≤ right.1)) ↔
        times.map (readingAt coefficient state) = values := by
  rw [fits_labelled_record_mergeSort, fits_labelled_record_zip_iff coefficient state times values lengths]

/-- Once the selected schedule is injective, a replaying candidate is the
unique possible initial state for that received exact word. -/
theorem replay_candidate_unique {R : Type*} [CommRing R]
    (coefficient : R) (times : List ℕ)
    (injective : Function.Injective
      (fun state : R × R => times.map (readingAt coefficient state)))
    (candidate actual : R × R) (values : List R)
    (candidateReplay : times.map (readingAt coefficient candidate) = values)
    (actualRecord : times.map (readingAt coefficient actual) = values) :
    candidate = actual := by
  exact injective (candidateReplay.trans actualRecord.symm)

/-- Equal replay lists give equal readings at every time appearing in the
caller-supplied list, even when times are not sorted. -/
theorem replay_eq_at_member {R : Type*} [CommRing R]
    (coefficient : R) (candidate actual : R × R) (times : List ℕ)
    (replayEqual : times.map (readingAt coefficient candidate) =
      times.map (readingAt coefficient actual))
    (time : ℕ) (member : time ∈ times) :
    readingAt coefficient candidate time = readingAt coefficient actual time := by
  induction times with
  | nil => simp at member
  | cons first rest induction_hypothesis =>
      simp only [List.map_cons, List.cons.injEq] at replayEqual
      rcases List.mem_cons.mp member with rfl | inRest
      · exact replayEqual.1
      · exact induction_hypothesis replayEqual.2 inRest

/-- The gcd-one scheduled-record injection transports to any caller order
containing the same first time and all its labelled later acquisitions. -/
theorem replay_injective_of_schedule_injective {modulus : ℕ} [NeZero modulus]
    (coefficient firstTime : ℕ) (lags times : List ℕ)
    (firstPresent : firstTime ∈ times)
    (lagsPresent : ∀ lag ∈ lags, lag + firstTime ∈ times)
    (scheduleInjective : Function.Injective
      (scheduleRecord coefficient firstTime lags : (ZMod modulus × ZMod modulus) →+ _)) :
    Function.Injective (fun state : ZMod modulus × ZMod modulus =>
      times.map (readingAt (coefficient : ZMod modulus) state)) := by
  intro candidate actual replayEqual
  apply scheduleInjective
  apply Prod.ext
  · simpa only [schedule_first_reading, readingAt] using
      replay_eq_at_member (coefficient : ZMod modulus) candidate actual times
        replayEqual firstTime firstPresent
  · funext index
    have present : lags.get index ∈ lags := List.get_mem lags index
    simpa only [schedule_later_reading, readingAt] using
      replay_eq_at_member (coefficient : ZMod modulus) candidate actual times
        replayEqual (lags.get index + firstTime) (lagsPresent _ present)

end Continuance.ScheduledRecovery
