import Continuance.ScheduledRecovery.PrimeDirections
import Continuance.ScheduledRecovery.PrimeSupport
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.PrimeFin

/-!
# Separation by acquisition-direction buckets

PUB02 Theorem 4.3. Reading zeros are classified by an actual annihilator
direction, then counted at the labelled acquisition indices. Multiplicities
are retained. The prime-field maximum is over the proved projective rank.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean Matrix

variable {K : Type*} [Field K]

/-- A row applied to a two-coordinate column state. -/
def rowReading (row state : K × K) : K := row.1 * state.1 + row.2 * state.2

/-- The perpendicular column used in the manuscript's attaining difference. -/
def perpendicular (row : K × K) : K × K := (row.2, -row.1)

/-- A perpendicular of a nonzero row is nonzero. -/
theorem perpendicular_nonzero (row : K × K) (nonzero : row ≠ 0) : perpendicular row ≠ 0 := by
  intro zero
  have second : row.2 = 0 := congrArg Prod.fst zero
  have first : row.1 = 0 := neg_eq_zero.mp (congrArg Prod.snd zero)
  apply nonzero
  exact Prod.ext first second

/-- A row annihilates its perpendicular column. -/
theorem row_reading_perpendicular (row : K × K) : rowReading row (perpendicular row) = 0 := by
  dsimp [rowReading, perpendicular]
  ring

/-- A zero two-row determinant means proportionality over the actual field. -/
theorem row_determinant_zero_iff_proportional (row reference : K × K) (nonzero : reference ≠ 0) :
    row.1 * reference.2 - row.2 * reference.1 = 0 ↔
      ∃ scalar : K, scalar • reference = row := by
  constructor
  · intro determinant_zero
    by_cases first_nonzero : reference.1 ≠ 0
    · refine ⟨row.1 / reference.1, ?_⟩
      apply Prod.ext
      · simp [first_nonzero]
      · change row.1 / reference.1 * reference.2 = row.2
        field_simp
        linear_combination determinant_zero
    · have first_zero : reference.1 = 0 := not_ne_iff.mp first_nonzero
      have second_nonzero : reference.2 ≠ 0 := by
        intro second_zero
        exact nonzero (Prod.ext first_zero second_zero)
      have row_first_zero : row.1 = 0 := by
        have product_zero : row.1 * reference.2 = 0 := by simpa [first_zero] using determinant_zero
        exact (mul_eq_zero.mp product_zero).resolve_right second_nonzero
      refine ⟨row.2 / reference.2, ?_⟩
      apply Prod.ext
      · simp [first_zero, row_first_zero]
      · simp [second_nonzero]
  · rintro ⟨scalar, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- A nonzero state's zero-reading rows comprise exactly one projective direction. -/
theorem row_reading_zero_iff_annihilator (row state : K × K) (nonzero : state ≠ 0) :
    rowReading row state = 0 ↔ ∃ scalar : K, scalar • perpendicular state = row := by
  rw [← row_determinant_zero_iff_proportional row (perpendicular state)
    (perpendicular_nonzero state nonzero)]
  dsimp [rowReading, perpendicular]
  constructor <;> intro zero <;> linear_combination -zero

/-- The actual row-reading vector at every labelled acquisition time. -/
def scheduledRowOutput {Index : Type*} (coefficient : K) (times : Index → ℕ) (state : K × K) : Index → K :=
  fun index => rowReading (samplingRow coefficient (times index)) state

/-- All zero reading directions coincide with the direction perpendicular to the state. -/
theorem scheduled_output_zero_iff_direction {Index : Type*}
    (coefficient : K) (times : Index → ℕ) (state : K × K) (nonzero : state ≠ 0) (index : Index) :
    scheduledRowOutput coefficient times state index = 0 ↔
      samplingDirection coefficient (times index) =
        Projectivization.mk K (perpendicular state) (perpendicular_nonzero state nonzero) := by
  rw [samplingDirection, Projectivization.mk_eq_mk_iff']
  exact row_reading_zero_iff_annihilator _ _ nonzero

/-- Once one acquisition vanishes, the exact zero positions are its rank-residue class. -/
theorem scheduled_output_zero_iff_class {Index : Type*} [Finite K]
    (coefficient : K) (times : Index → ℕ) (state : K × K) (nonzero : state ≠ 0)
    (base : Index) (base_zero : scheduledRowOutput coefficient times state base = 0) (index : Index) :
    scheduledRowOutput coefficient times state index = 0 ↔
      times index % samplingRank coefficient = times base % samplingRank coefficient := by
  rw [scheduled_output_zero_iff_direction coefficient times state nonzero index,
    ← (scheduled_output_zero_iff_direction coefficient times state nonzero base).mp base_zero,
    sampling_direction_eq_iff_mod]

/-- Every perpendicular sampling row gives exactly its acquisition-residue zero class. -/
theorem perpendicular_output_zero_iff_class {Index : Type*} [Finite K]
    (coefficient : K) (times : Index → ℕ) (base index : Index) :
    scheduledRowOutput coefficient times (perpendicular (samplingRow coefficient (times base))) index = 0 ↔
      times index % samplingRank coefficient = times base % samplingRank coefficient := by
  apply scheduled_output_zero_iff_class
    coefficient times _ (perpendicular_nonzero _ (sampling_row_nonzero _ _)) base
  exact row_reading_perpendicular _

/-- Number of labelled acquisitions in one direction class. -/
noncomputable def acquisitionBucket {Index : Type*} [Fintype Index]
    (coefficient : K) (times : Index → ℕ) (residue : ℕ) : ℕ :=
  (Finset.univ.filter (fun index => times index % samplingRank coefficient = residue)).card

/-- Largest class count, including classes absent from the acquisition schedule. -/
noncomputable def largestAcquisitionBucket {Index : Type*} [Fintype Index]
    (coefficient : K) (times : Index → ℕ) : ℕ :=
  Finset.univ.sup (fun residue : Fin (samplingRank coefficient) => acquisitionBucket coefficient times residue.val)

/-- Exact number of zero output positions, complementary to support weight. -/
def zeroOutputCount {Index R : Type*} [Fintype Index] [Zero R] [DecidableEq R]
    (output : Index → R) : ℕ := (Finset.univ.filter (fun index => output index = 0)).card

/-- Nonzero and zero position counts partition the full labelled record. -/
theorem support_weight_add_zero_count {Index R : Type*} [Fintype Index] [Zero R] [DecidableEq R]
    (output : Index → R) : supportWeight output + zeroOutputCount output = Fintype.card Index := by
  classical
  simpa only [supportWeight, outputSupport, zeroOutputCount, not_not, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun index => output index ≠ 0)

/-- No direction class contains more than all acquisitions. -/
theorem largest_acquisition_bucket_le_card {Index : Type*} [Fintype Index]
    (coefficient : K) (times : Index → ℕ) : largestAcquisitionBucket coefficient times ≤ Fintype.card Index := by
  apply Finset.sup_le
  intro residue _
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ

/-- Every class count is bounded by the maximum across the rank residues. -/
theorem acquisition_bucket_le_largest {Index : Type*} [Fintype Index]
    (coefficient : K) (times : Index → ℕ) (residue : Fin (samplingRank coefficient)) :
    acquisitionBucket coefficient times residue.val ≤ largestAcquisitionBucket coefficient times :=
  Finset.le_sup (f := fun residue : Fin (samplingRank coefficient) =>
    acquisitionBucket coefficient times residue.val) (Finset.mem_univ residue)

/-- A nonempty schedule has a nonempty largest class. -/
theorem largest_acquisition_bucket_positive {Index : Type*} [Fintype Index] [Nonempty Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) : 0 < largestAcquisitionBucket coefficient times := by
  classical
  let index := Classical.choice (inferInstance : Nonempty Index)
  let residue : Fin (samplingRank coefficient) := ⟨times index % samplingRank coefficient,
    Nat.mod_lt _ (sampling_rank_positive coefficient)⟩
  have positive : 0 < acquisitionBucket coefficient times residue.val :=
    Finset.card_pos.mpr ⟨index, by simp [residue]⟩
  exact positive.trans_le (acquisition_bucket_le_largest coefficient times residue)

variable [DecidableEq K]

/-- Every nonzero state difference has at most the largest class's number of zero outputs. -/
theorem scheduled_zero_count_le_largest {Index : Type*} [Fintype Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) (state : K × K) (nonzero : state ≠ 0) :
    zeroOutputCount (scheduledRowOutput coefficient times state) ≤ largestAcquisitionBucket coefficient times := by
  classical
  by_cases exists_zero : ∃ base, scheduledRowOutput coefficient times state base = 0
  · obtain ⟨base, base_zero⟩ := exists_zero
    have count_eq : zeroOutputCount (scheduledRowOutput coefficient times state) =
        acquisitionBucket coefficient times (times base % samplingRank coefficient) := by
      change (Finset.univ.filter (fun index => scheduledRowOutput coefficient times state index = 0)).card =
        (Finset.univ.filter (fun index => times index % samplingRank coefficient =
          times base % samplingRank coefficient)).card
      apply congrArg Finset.card
      ext index
      simp [scheduled_output_zero_iff_class coefficient times state nonzero base base_zero]
    rw [count_eq]
    exact acquisition_bucket_le_largest coefficient times
      ⟨times base % samplingRank coefficient, Nat.mod_lt _ (sampling_rank_positive coefficient)⟩
  · have count_zero : zeroOutputCount (scheduledRowOutput coefficient times state) = 0 := by
      simp [zeroOutputCount, not_exists.mp exists_zero]
    rw [count_zero]
    exact Nat.zero_le _

/-- The exact prime-field lower bound for every nonzero state difference. -/
theorem scheduled_support_lower_bound {Index : Type*} [Fintype Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) (state : K × K) (nonzero : state ≠ 0) :
    Fintype.card Index - largestAcquisitionBucket coefficient times ≤
      supportWeight (scheduledRowOutput coefficient times state) := by
  have balance := support_weight_add_zero_count (scheduledRowOutput coefficient times state)
  have zero_bound := scheduled_zero_count_le_largest coefficient times state nonzero
  omega


omit [DecidableEq K] in
/-- A nonempty schedule has a largest residue class and an actual acquisition in it. -/
theorem exists_largest_acquisition_class {Index : Type*} [Fintype Index] [Nonempty Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) :
    ∃ residue : Fin (samplingRank coefficient),
      acquisitionBucket coefficient times residue.val = largestAcquisitionBucket coefficient times ∧
        ∃ base : Index, times base % samplingRank coefficient = residue.val := by
  classical
  let : NeZero (samplingRank coefficient) := ⟨Nat.ne_of_gt (sampling_rank_positive coefficient)⟩
  obtain ⟨residue, _, largest⟩ := Finset.sup_mem_of_nonempty
    (s := Finset.univ) (f := fun residue : Fin (samplingRank coefficient) =>
      acquisitionBucket coefficient times residue.val) Finset.univ_nonempty
  change acquisitionBucket coefficient times residue.val = largestAcquisitionBucket coefficient times at largest
  refine ⟨residue, largest, ?_⟩
  have positive : 0 < acquisitionBucket coefficient times residue.val := by
    rw [largest]
    exact largest_acquisition_bucket_positive coefficient times
  obtain ⟨base, member⟩ := Finset.card_pos.mp positive
  exact ⟨base, (Finset.mem_filter.mp member).2⟩

/-- Any acquisition in a largest class supplies the manuscript's attaining perpendicular. -/
theorem perpendicular_attains_largest_class {Index : Type*} [Fintype Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) (base : Index)
    (largest : acquisitionBucket coefficient times (times base % samplingRank coefficient) =
      largestAcquisitionBucket coefficient times) :
    supportWeight (scheduledRowOutput coefficient times
      (perpendicular (samplingRow coefficient (times base)))) =
        Fintype.card Index - largestAcquisitionBucket coefficient times := by
  have zero_count : zeroOutputCount (scheduledRowOutput coefficient times
      (perpendicular (samplingRow coefficient (times base)))) =
        acquisitionBucket coefficient times (times base % samplingRank coefficient) := by
    change (Finset.univ.filter (fun index => scheduledRowOutput coefficient times
      (perpendicular (samplingRow coefficient (times base))) index = 0)).card =
        (Finset.univ.filter (fun index => times index % samplingRank coefficient =
          times base % samplingRank coefficient)).card
    apply congrArg Finset.card
    ext index
    simp [perpendicular_output_zero_iff_class]
  have balance := support_weight_add_zero_count (scheduledRowOutput coefficient times
    (perpendicular (samplingRow coefficient (times base))))
  rw [zero_count, largest] at balance
  omega

/-- The prime-field bound is attained by a nonzero perpendicular of an actual sampled row. -/
theorem exists_perpendicular_attaining_support {Index : Type*} [Fintype Index] [Nonempty Index] [Finite K]
    (coefficient : K) (times : Index → ℕ) :
    ∃ base : Index, perpendicular (samplingRow coefficient (times base)) ≠ 0 ∧
      supportWeight (scheduledRowOutput coefficient times
        (perpendicular (samplingRow coefficient (times base)))) =
          Fintype.card Index - largestAcquisitionBucket coefficient times := by
  obtain ⟨residue, largest, base, base_eq⟩ := exists_largest_acquisition_class coefficient times
  refine ⟨base, perpendicular_nonzero _ (sampling_row_nonzero _ _), ?_⟩
  apply perpendicular_attains_largest_class
  rwa [base_eq]

/-- The actual matrix of all first-coordinate rows at the specified acquisition indices. -/
def scheduledSamplingMatrix {R Index : Type*} [CommRing R]
    (coefficient : R) (times : Index → ℕ) : Matrix Index (Fin 2) R :=
  fun index column => (updateMatrix coefficient ^ times index) 0 column

omit [DecidableEq K] in
/-- Actual matrix outputs equal the row readings, with the same labelled coordinate indices. -/
theorem scheduled_matrix_pair_output {Index : Type*}
    (coefficient : K) (times : Index → ℕ) (state : K × K) :
    scheduledSamplingMatrix coefficient times *ᵥ ![state.1, state.2] =
      scheduledRowOutput coefficient times state := by
  ext index
  have row_eq := congrArg (fun row : K × K => row.1 * state.1 + row.2 * state.2)
    (sampling_row_matrix_power coefficient (times index))
  simpa only [scheduledSamplingMatrix, scheduledRowOutput, rowReading, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using row_eq.symm

/-- Any two-entry state vector is precisely the displayed pair of its coordinates. -/
theorem state_vector_pair_eta {R : Type*} (state : Fin 2 → R) : ![state 0, state 1] = state := by
  funext index
  fin_cases index <;> rfl

/-- Nonzero two-entry vectors and nonzero coordinate pairs are equivalent. -/
theorem state_vector_pair_nonzero {R : Type*} [Zero R] (state : Fin 2 → R) (nonzero : state ≠ 0) :
    (state 0, state 1) ≠ 0 := by
  intro zero_pair
  apply nonzero
  rw [← state_vector_pair_eta state]
  have first := congrArg Prod.fst zero_pair
  have second := congrArg Prod.snd zero_pair
  change state 0 = 0 at first
  change state 1 = 0 at second
  rw [first, second]
  funext index
  fin_cases index <;> rfl

/-- Exact prime-field minimum for every nonempty labelled acquisition schedule. -/
theorem prime_schedule_minimum_support {Index : Type*} [Fintype Index] [Nonempty Index]
    (prime : ℕ) [Fact prime.Prime] (coefficient : ZMod prime) (times : Index → ℕ) :
    minimumCompositeSupport (scheduledSamplingMatrix coefficient times) =
      Fintype.card Index - largestAcquisitionBucket coefficient times := by
  obtain ⟨base, nonzero, attaining⟩ := exists_perpendicular_attaining_support coefficient times
  let witness := perpendicular (samplingRow coefficient (times base))
  have vector_nonzero : ![witness.1, witness.2] ≠ (0 : Fin 2 → ZMod prime) := by
    intro zero_vector
    apply nonzero
    exact Prod.ext (congrFun zero_vector 0) (congrFun zero_vector 1)
  apply minimum_support_eq_of_certificate _ _ ![witness.1, witness.2] vector_nonzero
  · rw [scheduled_matrix_pair_output]
    exact attaining
  · intro state state_nonzero
    rw [← state_vector_pair_eta state]
    rw [scheduled_matrix_pair_output coefficient times (state 0, state 1)]
    exact scheduled_support_lower_bound coefficient times _ (state_vector_pair_nonzero state state_nonzero)


/-- Entrywise reduction of the actual schedule matrix is the same schedule over the smaller ring. -/
theorem scheduled_matrix_reduction {Index : Type*} {modulus divisor : ℕ}
    (divides : divisor ∣ modulus) (coefficient : ℕ) (times : Index → ℕ) :
    reduceMatrix divides (scheduledSamplingMatrix (coefficient : ZMod modulus) times) =
      scheduledSamplingMatrix (coefficient : ZMod divisor) times := by
  have update_eq : (updateMatrix (coefficient : ZMod modulus)).map
      (ZMod.castHom divides (ZMod divisor)) = updateMatrix (coefficient : ZMod divisor) := by
    ext row column
    fin_cases row <;> fin_cases column <;>
      simp [updateMatrix, ZMod.cast_one divides]
  ext index column
  change ((updateMatrix (coefficient : ZMod modulus) ^ times index).map
    (ZMod.castHom divides (ZMod divisor))) 0 column = _
  rw [Matrix.map_pow, update_eq]
  rfl

/-- The finite set of actual prime factors, with the membership proof retained. -/
abbrev SchedulePrimeFactor (modulus : ℕ) := {prime : ℕ // prime ∈ modulus.primeFactors}

/-- Largest direction bucket over the chosen prime factor. -/
noncomputable def primeFactorBucket {Index : Type*} [Fintype Index] {modulus : ℕ}
    (coefficient : ℕ) (times : Index → ℕ) (factor : SchedulePrimeFactor modulus) : ℕ :=
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  largestAcquisitionBucket (coefficient : ZMod factor.val) times

/-- The manuscript's maximum over every prime factor and every acquisition direction class. -/
noncomputable def largestPrimeAcquisitionBucket {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) : ℕ :=
  Finset.univ.sup (primeFactorBucket (modulus := modulus) coefficient times)

/-- Each chosen prime-factor maximum is bounded by the composite maximum. -/
theorem prime_factor_bucket_le_largest {Index : Type*} [Fintype Index] {modulus : ℕ}
    (coefficient : ℕ) (times : Index → ℕ) (factor : SchedulePrimeFactor modulus) :
    primeFactorBucket coefficient times factor ≤ largestPrimeAcquisitionBucket modulus coefficient times :=
  Finset.le_sup (f := primeFactorBucket coefficient times) (Finset.mem_univ factor)

/-- All prime-factor classes contain at most the number of acquisitions. -/
theorem largest_prime_acquisition_bucket_le_card {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) :
    largestPrimeAcquisitionBucket modulus coefficient times ≤ Fintype.card Index := by
  apply Finset.sup_le
  intro factor _
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  exact largest_acquisition_bucket_le_card (coefficient : ZMod factor.val) times

/-- Every admitted modulus has an actual prime factor. -/
theorem schedule_prime_factor_nonempty (modulus : ℕ) (admitted : 2 ≤ modulus) :
    Nonempty (SchedulePrimeFactor modulus) := by
  obtain ⟨prime, prime_is_prime, divides⟩ := Nat.exists_prime_and_dvd (by omega : modulus ≠ 1)
  exact ⟨prime, prime_is_prime.mem_primeFactors divides (by omega)⟩

/-- The outer largest count is attained by one of the actual prime factors. -/
theorem exists_largest_prime_factor {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    ∃ factor : SchedulePrimeFactor modulus, primeFactorBucket coefficient times factor =
      largestPrimeAcquisitionBucket modulus coefficient times := by
  classical
  let := schedule_prime_factor_nonempty modulus admitted
  obtain ⟨factor, _, largest⟩ := Finset.sup_mem_of_nonempty
    (s := Finset.univ) (f := primeFactorBucket (modulus := modulus) coefficient times) Finset.univ_nonempty
  exact ⟨factor, largest⟩

/-- Exact composite-modulus separation: number of acquisitions minus the largest prime class. -/
theorem composite_schedule_minimum_support {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    minimumCompositeSupport (scheduledSamplingMatrix (coefficient : ZMod modulus) times) =
      Fintype.card Index - largestPrimeAcquisitionBucket modulus coefficient times := by
  rw [minimum_support_eq_prime_minimum _ admitted]
  apply Nat.le_antisymm
  · obtain ⟨factor, largest⟩ := exists_largest_prime_factor modulus coefficient times admitted
    have prime_is_prime := Nat.prime_of_mem_primeFactors factor.property
    have divides := Nat.dvd_of_mem_primeFactors factor.property
    let : Fact factor.val.Prime := ⟨prime_is_prime⟩
    have member : minimumCompositeSupport
        (reduceMatrix divides (scheduledSamplingMatrix (coefficient : ZMod modulus) times)) ∈
        primeMinimumWeights (scheduledSamplingMatrix (coefficient : ZMod modulus) times) :=
      ⟨factor.val, prime_is_prime, divides, rfl⟩
    have bound := Nat.sInf_le member
    rw [scheduled_matrix_reduction, prime_schedule_minimum_support] at bound
    change _ ≤ Fintype.card Index - primeFactorBucket coefficient times factor at bound
    rw [largest] at bound
    exact bound
  · obtain ⟨prime, prime_is_prime, divides, minimum_eq⟩ := Nat.sInf_mem
      (prime_minimum_weights_nonempty (scheduledSamplingMatrix (coefficient : ZMod modulus) times) admitted)
    let : Fact prime.Prime := ⟨prime_is_prime⟩
    let factor : SchedulePrimeFactor modulus :=
      ⟨prime, prime_is_prime.mem_primeFactors divides (NeZero.ne modulus)⟩
    have bucket_bound := prime_factor_bucket_le_largest coefficient times factor
    have difference_bound := Nat.sub_le_sub_left bucket_bound (Fintype.card Index)
    rw [scheduled_matrix_reduction, prime_schedule_minimum_support] at minimum_eq
    change Fintype.card Index - primeFactorBucket coefficient times factor = _ at minimum_eq
    exact difference_bound.trans_eq minimum_eq

/-- The largest prime count is positive for a nonempty schedule and admitted modulus. -/
theorem largest_prime_acquisition_bucket_positive {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    0 < largestPrimeAcquisitionBucket modulus coefficient times := by
  let := schedule_prime_factor_nonempty modulus admitted
  let factor := Classical.choice (inferInstance : Nonempty (SchedulePrimeFactor modulus))
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  exact (largest_acquisition_bucket_positive (coefficient : ZMod factor.val) times).trans_le
    (prime_factor_bucket_le_largest coefficient times factor)


/-- Each actual composite matrix slot is the first-coordinate reading at its absolute time. -/
theorem scheduled_matrix_actual_reading {R Index : Type*} [CommRing R]
    (coefficient : R) (times : Index → ℕ) (state : R × R) (index : Index) :
    (scheduledSamplingMatrix coefficient times *ᵥ ![state.1, state.2]) index =
      ((advance coefficient)^[times index] state).1 := by
  cases time_eq : times index with
  | zero => simp [scheduledSamplingMatrix, time_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | succ time =>
      simp [scheduledSamplingMatrix, time_eq, update_matrix_power,
        repeated_continuation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Weights between all distinct initial states, including equal output records. -/
def recordSeparationWeights {Index : Type*} [Fintype Index] {modulus : ℕ}
    (matrix : Matrix Index (Fin 2) (ZMod modulus)) : Set ℕ :=
  {weight | ∃ left right : Fin 2 → ZMod modulus, left ≠ right ∧
    supportWeight (matrix *ᵥ left - matrix *ᵥ right) = weight}

/-- Differences between distinct states give exactly all nonzero-state output weights. -/
theorem record_separation_weights_eq {Index : Type*} [Fintype Index] {modulus : ℕ}
    (matrix : Matrix Index (Fin 2) (ZMod modulus)) :
    recordSeparationWeights matrix = compositeSupportWeights matrix := by
  ext weight
  constructor
  · rintro ⟨left, right, different, same_weight⟩
    refine ⟨left - right, sub_ne_zero.mpr different, ?_⟩
    rw [Matrix.mulVec_sub]
    exact same_weight
  · rintro ⟨difference, nonzero, same_weight⟩
    refine ⟨difference, 0, nonzero, ?_⟩
    simpa only [Matrix.mulVec_zero, sub_zero] using same_weight

/-- The manuscript's separation retains distinct-state ambiguity, even at duplicate codewords. -/
noncomputable def scheduleStateDistance {Index : Type*} [Fintype Index]
    (modulus coefficient : ℕ) (times : Index → ℕ) : ℕ :=
  sInf (recordSeparationWeights (scheduledSamplingMatrix (coefficient : ZMod modulus) times))

/-- Exact state-separation formula for the actual complete scheduled record. -/
theorem schedule_state_distance_formula {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    scheduleStateDistance modulus coefficient times =
      Fintype.card Index - largestPrimeAcquisitionBucket modulus coefficient times := by
  unfold scheduleStateDistance
  rw [record_separation_weights_eq]
  exact composite_schedule_minimum_support modulus coefficient times admitted

/-- The explicit lifted perpendicular difference from a chosen prime and acquisition. -/
def primeClassWitness {Index : Type*} {modulus : ℕ}
    (coefficient : ℕ) (times : Index → ℕ) (factor : SchedulePrimeFactor modulus) (base : Index) :
    Fin 2 → ZMod modulus :=
  liftVector (Nat.dvd_of_mem_primeFactors factor.property)
    ![(updateMatrix (coefficient : ZMod factor.val) ^ times base) 0 1,
      -(updateMatrix (coefficient : ZMod factor.val) ^ times base) 0 0]

/-- Every globally largest sampled prime class supplies an explicit nonzero attaining difference. -/
theorem prime_class_witness_attains {Index : Type*} [Fintype Index] {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (times : Index → ℕ) (factor : SchedulePrimeFactor modulus)
    [Fact factor.val.Prime] (base : Index)
    (largest : acquisitionBucket (coefficient : ZMod factor.val) times
      (times base % samplingRank (coefficient : ZMod factor.val)) =
        largestPrimeAcquisitionBucket modulus coefficient times) :
    primeClassWitness coefficient times factor base ≠ 0 ∧
      supportWeight (scheduledSamplingMatrix (coefficient : ZMod modulus) times *ᵥ
        primeClassWitness coefficient times factor base) =
          Fintype.card Index - largestPrimeAcquisitionBucket modulus coefficient times := by
  let row := samplingRow (coefficient : ZMod factor.val) (times base)
  let witness := perpendicular row
  let divides := Nat.dvd_of_mem_primeFactors factor.property
  have displayed : primeClassWitness coefficient times factor base =
      liftVector divides ![witness.1, witness.2] := by
    dsimp only [primeClassWitness, witness, row, perpendicular]
    rw [sampling_row_matrix_power]
  have nonzero : ![witness.1, witness.2] ≠ (0 : Fin 2 → ZMod factor.val) := by
    intro zero
    apply perpendicular_nonzero row (sampling_row_nonzero _ _)
    exact Prod.ext (congrFun zero 0) (congrFun zero 1)
  constructor
  · rw [displayed]
    exact fun zero => nonzero ((lift_vector_eq_zero_iff divides _).mp zero)
  · rw [displayed, matrix_lift_support_weight, scheduled_matrix_reduction, scheduled_matrix_pair_output]
    have local_bound := acquisition_bucket_le_largest (coefficient : ZMod factor.val) times
      ⟨times base % samplingRank (coefficient : ZMod factor.val),
        Nat.mod_lt _ (sampling_rank_positive _)⟩
    change acquisitionBucket (coefficient : ZMod factor.val) times
      (times base % samplingRank (coefficient : ZMod factor.val)) ≤
        largestAcquisitionBucket (coefficient : ZMod factor.val) times at local_bound
    have global_bound := prime_factor_bucket_le_largest coefficient times factor
    change largestAcquisitionBucket (coefficient : ZMod factor.val) times ≤ _ at global_bound
    have local_largest : acquisitionBucket (coefficient : ZMod factor.val) times
        (times base % samplingRank (coefficient : ZMod factor.val)) =
          largestAcquisitionBucket (coefficient : ZMod factor.val) times := by omega
    have equal_max : largestAcquisitionBucket (coefficient : ZMod factor.val) times =
        largestPrimeAcquisitionBucket modulus coefficient times := by omega
    rw [perpendicular_attains_largest_class _ _ base local_largest, equal_max]

/-- Some actual prime and acquisition attain the full composite state distance. -/
theorem exists_prime_class_attaining_distance {Index : Type*} [Fintype Index] [Nonempty Index]
    (modulus coefficient : ℕ) [NeZero modulus] (times : Index → ℕ) (admitted : 2 ≤ modulus) :
    ∃ factor : SchedulePrimeFactor modulus, ∃ base : Index,
      primeClassWitness coefficient times factor base ≠ 0 ∧
        supportWeight (scheduledSamplingMatrix (coefficient : ZMod modulus) times *ᵥ
          primeClassWitness coefficient times factor base) = scheduleStateDistance modulus coefficient times := by
  obtain ⟨factor, largest_prime⟩ := exists_largest_prime_factor modulus coefficient times admitted
  let : Fact factor.val.Prime := ⟨Nat.prime_of_mem_primeFactors factor.property⟩
  obtain ⟨residue, largest_class, base, same_residue⟩ :=
    exists_largest_acquisition_class (coefficient : ZMod factor.val) times
  have largest : acquisitionBucket (coefficient : ZMod factor.val) times
      (times base % samplingRank (coefficient : ZMod factor.val)) =
        largestPrimeAcquisitionBucket modulus coefficient times := by
    rw [same_residue, largest_class]
    exact largest_prime
  obtain ⟨nonzero, weight⟩ := prime_class_witness_attains coefficient times factor base largest
  refine ⟨factor, base, nonzero, ?_⟩
  rw [schedule_state_distance_formula modulus coefficient times admitted]
  exact weight

/-- The three acquisition times 0, 1, 3 give the earlier exact modulo-six matrix. -/
theorem modulo6_schedule_example :
    scheduleStateDistance 6 1 (![0, 1, 3] : Fin 3 → ℕ) = 1 ∧
      supportWeight (scheduledSamplingMatrix (1 : ZMod 6) (![0, 1, 3] : Fin 3 → ℕ) *ᵥ
        ![0, 3]) = 1 := by
  have actual_matrix : scheduledSamplingMatrix (1 : ZMod 6) (![0, 1, 3] : Fin 3 → ℕ) =
      supportExampleMatrix := by decide
  rw [show scheduleStateDistance 6 1 (![0, 1, 3] : Fin 3 → ℕ) =
      minimumCompositeSupport (scheduledSamplingMatrix (1 : ZMod 6) (![0, 1, 3] : Fin 3 → ℕ)) by
        simp [scheduleStateDistance, record_separation_weights_eq,
          minimumCompositeSupport]]
  rw [actual_matrix]
  exact ⟨modulo6_prime_support_example.1, modulo6_prime_support_example.2.2.2⟩

end Continuance.ScheduledRecovery
