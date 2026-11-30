import Continuance.ScheduledRecovery.Separation
import Mathlib.Data.Fintype.Fin

/-!
# Finite-list distance buckets and the source witness

PUB02 `state_distance` counts acquisition times by their residue modulo each
prime-field rank. `distance_witness` chooses a largest observed class and lifts
the perpendicular of its sampling row by `q/p`. This file connects those
list operations to the checked indexed separation theorem. Factor extraction,
Python object semantics and the runtime `Counter` implementation are separate.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean Matrix

/-- Frequency of a residue in the source-shaped list of time residues. -/
def listClassCount (times : List ℕ) (rank residue : ℕ) : ℕ :=
  (times.map (· % rank)).count residue

/-- A list frequency is exactly the corresponding labelled acquisition bucket. -/
theorem list_class_count_eq_acquisition_bucket (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) (times : List ℕ) (residue : ℕ) :
    listClassCount times (samplingRank coefficient) residue =
      acquisitionBucket coefficient times.get residue := by
  classical
  let v : List.Vector ℕ times.length :=
    List.Vector.ofFn (fun i => times.get i % samplingRank coefficient)
  have h := Fin.card_filter_univ_eq_vector_get_eq_count residue v
  have hv : v.toList = times.map (· % samplingRank coefficient) := by
    calc
      v.toList = List.ofFn (fun i : Fin times.length => times.get i % samplingRank coefficient) := by
        rw [List.Vector.toList_ofFn]
      _ = List.map (· % samplingRank coefficient) (List.ofFn times.get) := by
        simp only [List.map_ofFn, Function.comp_def]
      _ = times.map (· % samplingRank coefficient) := by rw [List.ofFn_get]
  rw [hv] at h
  simpa [listClassCount, acquisitionBucket, v, List.Vector.get_ofFn] using h.symm


/-- Maximum over all rank residues, including classes absent from the list. -/
def listLargestClassCount (times : List ℕ) (rank : ℕ) : ℕ :=
  Finset.univ.sup (fun residue : Fin rank => listClassCount times rank residue.val)

theorem list_largest_class_eq_acquisition_bucket (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) (times : List ℕ) :
    listLargestClassCount times (samplingRank coefficient) =
      largestAcquisitionBucket coefficient times.get := by
  classical
  unfold listLargestClassCount largestAcquisitionBucket
  apply Finset.sup_congr rfl
  intro residue _
  exact list_class_count_eq_acquisition_bucket prime coefficient times residue.val


/-- Largest list bucket over the actual prime factors and their proved ranks. -/
noncomputable def listPrimeBucketMax (modulus coefficient : ℕ) (times : List ℕ) : ℕ :=
  Finset.univ.sup (fun factor : SchedulePrimeFactor modulus =>
    let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
    listLargestClassCount times (samplingRank (coefficient : ZMod factor.val)))

theorem list_prime_bucket_max_eq (modulus coefficient : ℕ) (times : List ℕ) :
    listPrimeBucketMax modulus coefficient times =
      largestPrimeAcquisitionBucket modulus coefficient times.get := by
  classical
  unfold listPrimeBucketMax largestPrimeAcquisitionBucket
  apply Finset.sup_congr rfl
  intro factor _
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  exact list_largest_class_eq_acquisition_bucket factor.val
    (coefficient : ZMod factor.val) times

theorem list_distance_eq_schedule_distance (modulus coefficient : ℕ) [NeZero modulus]
    (times : List ℕ) (nonempty : times ≠ []) (admitted : 2 ≤ modulus) :
    times.length - listPrimeBucketMax modulus coefficient times =
      scheduleStateDistance modulus coefficient times.get := by
  let : Nonempty (Fin times.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff_ne_nil.mpr nonempty)
  rw [list_prime_bucket_max_eq, schedule_state_distance_formula modulus coefficient times.get admitted]
  simp only [Fintype.card_fin]


/-- Maximum over just the observed classes, as in `Counter(...).values()`. -/
def observedLargestClassCount (times : List ℕ) (rank : ℕ) : ℕ :=
  (times.map (· % rank)).toFinset.sup (fun residue => listClassCount times rank residue)

theorem observed_largest_eq_all (times : List ℕ) (rank : ℕ) (rank_positive : 0 < rank) :
    observedLargestClassCount times rank = listLargestClassCount times rank := by
  classical
  unfold observedLargestClassCount listLargestClassCount
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro residue member
    have in_list : residue ∈ times.map (· % rank) := List.mem_toFinset.mp member
    obtain ⟨time, _, rfl⟩ := List.mem_map.mp in_list
    let cls : Fin rank := ⟨time % rank, Nat.mod_lt _ rank_positive⟩
    exact Finset.le_sup (s := Finset.univ) (f := fun c : Fin rank =>
      listClassCount times rank c.val) (Finset.mem_univ cls)
  · apply Finset.sup_le
    intro residue _
    by_cases member : residue.val ∈ (times.map (· % rank)).toFinset
    · exact Finset.le_sup (s := (times.map (· % rank)).toFinset)
        (f := fun r => listClassCount times rank r) member
    · have absent : residue.val ∉ times.map (· % rank) :=
        fun in_list => member (List.mem_toFinset.mpr in_list)
      have zero : listClassCount times rank residue.val = 0 :=
        List.count_eq_zero_of_not_mem absent
      simp [zero]


/-- Maximum observed class count over all prime factors. -/
noncomputable def observedPrimeBucketMax (modulus coefficient : ℕ) (times : List ℕ) : ℕ :=
  Finset.univ.sup (fun factor : SchedulePrimeFactor modulus =>
    let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
    observedLargestClassCount times (samplingRank (coefficient : ZMod factor.val)))

theorem observed_prime_bucket_max_eq (modulus coefficient : ℕ) (times : List ℕ) :
    observedPrimeBucketMax modulus coefficient times = listPrimeBucketMax modulus coefficient times := by
  classical
  unfold observedPrimeBucketMax listPrimeBucketMax
  apply Finset.sup_congr rfl
  intro factor _
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  exact observed_largest_eq_all times _ (sampling_rank_positive (coefficient : ZMod factor.val))

theorem observed_list_distance_eq_schedule_distance (modulus coefficient : ℕ) [NeZero modulus]
    (times : List ℕ) (nonempty : times ≠ []) (admitted : 2 ≤ modulus) :
    times.length - observedPrimeBucketMax modulus coefficient times =
      scheduleStateDistance modulus coefficient times.get := by
  rw [observed_prime_bucket_max_eq]
  exact list_distance_eq_schedule_distance modulus coefficient times nonempty admitted



/-- The perpendicular at a class representative vanishes at exactly that class. -/
theorem residue_perpendicular_zero_iff (prime : ℕ) [Fact prime.Prime]
    (coefficient : ZMod prime) (times : List ℕ)
    (residue : Fin (samplingRank coefficient)) (index : Fin times.length) :
    scheduledRowOutput coefficient times.get
      (perpendicular (samplingRow coefficient residue.val)) index = 0 ↔
        times.get index % samplingRank coefficient = residue.val := by
  change rowReading (samplingRow coefficient (times.get index))
    (perpendicular (samplingRow coefficient residue.val)) = 0 ↔ _
  rw [show rowReading (samplingRow coefficient (times.get index))
      (perpendicular (samplingRow coefficient residue.val)) =
      (samplingRow coefficient (times.get index)).1 * (samplingRow coefficient residue.val).2 -
        (samplingRow coefficient (times.get index)).2 * (samplingRow coefficient residue.val).1 by
        simp [rowReading, perpendicular, mul_neg, sub_eq_add_neg]]
  rw [row_determinant_zero_iff_proportional _ _
    (sampling_row_nonzero coefficient residue.val),
    sampling_rows_proportional_iff_mod, Nat.mod_eq_of_lt residue.isLt]



/-- The supplied `row(cls,p,kappa)` perpendicular, lifted by `q/p`. -/
def residueClassWitness {modulus : ℕ} (coefficient : ℕ)
    (factor : SchedulePrimeFactor modulus) [Fact factor.val.Prime]
    (residue : Fin (samplingRank (coefficient : ZMod factor.val))) :
    Fin 2 → ZMod modulus :=
  let row := samplingRow (coefficient : ZMod factor.val) residue.val
  liftVector (Nat.dvd_of_mem_primeFactors factor.property) ![row.2, -row.1]

/-- The exact source-shaped lifted vector is nonzero and has the class's weight. -/
theorem residue_class_witness_weight {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ)
    (factor : SchedulePrimeFactor modulus) [Fact factor.val.Prime]
    (residue : Fin (samplingRank (coefficient : ZMod factor.val))) :
    residueClassWitness coefficient factor residue ≠ 0 ∧
      supportWeight (scheduledSamplingMatrix (coefficient : ZMod modulus) times.get *ᵥ
        residueClassWitness coefficient factor residue) =
          times.length - listClassCount times (samplingRank (coefficient : ZMod factor.val)) residue.val := by
  let row := samplingRow (coefficient : ZMod factor.val) residue.val
  let witness := perpendicular row
  let divides := Nat.dvd_of_mem_primeFactors factor.property
  have displayed : residueClassWitness coefficient factor residue =
      liftVector divides ![witness.1, witness.2] := by
    rfl
  have nonzero : ![witness.1, witness.2] ≠ (0 : Fin 2 → ZMod factor.val) := by
    intro zero
    apply perpendicular_nonzero row (sampling_row_nonzero _ _)
    exact Prod.ext (congrFun zero 0) (congrFun zero 1)
  constructor
  · rw [displayed]
    exact fun zero => nonzero ((lift_vector_eq_zero_iff divides _).mp zero)
  · rw [displayed, matrix_lift_support_weight, scheduled_matrix_reduction,
      scheduled_matrix_pair_output]
    have zero_count : zeroOutputCount (scheduledRowOutput (coefficient : ZMod factor.val)
        times.get witness) = acquisitionBucket (coefficient : ZMod factor.val) times.get residue.val := by
      change (Finset.univ.filter (fun index => scheduledRowOutput
        (coefficient : ZMod factor.val) times.get witness index = 0)).card =
        (Finset.univ.filter (fun index => times.get index %
          samplingRank (coefficient : ZMod factor.val) = residue.val)).card
      apply congrArg Finset.card
      ext index
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact residue_perpendicular_zero_iff factor.val
        (coefficient : ZMod factor.val) times residue index
    have balance := support_weight_add_zero_count (scheduledRowOutput
      (coefficient : ZMod factor.val) times.get witness)
    rw [zero_count, ← list_class_count_eq_acquisition_bucket factor.val
      (coefficient : ZMod factor.val) times] at balance
    simp only [Fintype.card_fin] at balance
    omega



/-- A class selected by the global maximum gives the exact schedule distance. -/
theorem observed_class_witness_attains {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : List ℕ) (nonempty : times ≠ [])
    (admitted : 2 ≤ modulus) (factor : SchedulePrimeFactor modulus)
    [Fact factor.val.Prime]
    (residue : Fin (samplingRank (coefficient : ZMod factor.val)))
    (largest : listClassCount times (samplingRank (coefficient : ZMod factor.val)) residue.val =
      observedPrimeBucketMax modulus coefficient times) :
    residueClassWitness coefficient factor residue ≠ 0 ∧
      supportWeight (scheduledSamplingMatrix (coefficient : ZMod modulus) times.get *ᵥ
        residueClassWitness coefficient factor residue) =
          scheduleStateDistance modulus coefficient times.get := by
  obtain ⟨nonzero, weight⟩ := residue_class_witness_weight coefficient times factor residue
  refine ⟨nonzero, ?_⟩
  rw [weight, largest]
  exact observed_list_distance_eq_schedule_distance modulus coefficient times nonempty admitted

end Continuance.ScheduledRecovery
