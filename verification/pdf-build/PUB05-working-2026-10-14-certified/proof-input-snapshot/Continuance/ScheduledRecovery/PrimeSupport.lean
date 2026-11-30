import Continuance.ScheduledRecovery.Fibres
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Exact support reduction to prime factors

PUB02 Lemma 4.2. The additive lift sends a residue z modulo p to
(q/p)z modulo q. It is injective and its range is precisely the residues
killed by p. No field assumption is made for the composite modulus.
-/

namespace Continuance.ScheduledRecovery

open Continuance.NumberOcean Matrix

variable {modulus divisor : ℕ} [NeZero modulus] [NeZero divisor]

/-- Lift residues of a divisor into the composite-modulus additive group. -/
def divisorLift (divides : divisor ∣ modulus) : ZMod divisor →+ ZMod modulus :=
  ZMod.lift divisor ⟨(scalarReading ((modulus / divisor : ℕ) : ZMod modulus)).comp
    (Int.castAddHom (ZMod modulus)), by
      change ((modulus / divisor : ℕ) : ZMod modulus) * ((divisor : ℤ) : ZMod modulus) = 0
      rw [Int.cast_natCast]
      rw [← Nat.cast_mul, Nat.div_mul_cancel divides, ZMod.natCast_self]⟩

omit [NeZero modulus] [NeZero divisor] in
/-- The lift is exactly multiplication of an integer representative by q/p. -/
theorem divisor_lift_intCast (divides : divisor ∣ modulus) (integer : ℤ) :
    divisorLift divides (integer : ZMod divisor) =
      ((modulus / divisor : ℕ) : ZMod modulus) * (integer : ZMod modulus) := by
  unfold divisorLift
  exact ZMod.lift_coe divisor _ integer

omit [NeZero modulus] [NeZero divisor] in
/-- The same representative formula for natural numbers. -/
theorem divisor_lift_natCast (divides : divisor ∣ modulus) (integer : ℕ) :
    divisorLift divides (integer : ZMod divisor) =
      ((modulus / divisor : ℕ) : ZMod modulus) * (integer : ZMod modulus) := by
  simpa using divisor_lift_intCast divides (integer : ℤ)

/-- Exact cancellation shows the lift loses no residue information. -/
theorem divisor_lift_injective (divides : divisor ∣ modulus) :
    Function.Injective (divisorLift divides) := by
  rw [divisorLift, ZMod.lift_injective]
  intro integer zero
  change ((modulus / divisor : ℕ) : ZMod modulus) * (integer : ZMod modulus) = 0 at zero
  have divisible : (modulus : ℤ) ∣ ((modulus / divisor : ℕ) : ℤ) * integer :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa only [Int.cast_mul, Int.cast_natCast] using zero)
  have quotient_positive : 0 < modulus / divisor :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos modulus) divides) (NeZero.pos divisor)
  have factorization : (modulus : ℤ) = ((modulus / divisor : ℕ) : ℤ) * (divisor : ℤ) := by
    exact_mod_cast (Nat.div_mul_cancel divides).symm
  rw [factorization, Int.mul_dvd_mul_iff_left (by exact_mod_cast Nat.ne_of_gt quotient_positive)] at divisible
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divisible

/-- The lift preserves the zero/nonzero test exactly. -/
theorem divisor_lift_eq_zero_iff (divides : divisor ∣ modulus) (value : ZMod divisor) :
    divisorLift divides value = 0 ↔ value = 0 := by
  rw [← (divisorLift divides).map_zero]
  exact (divisor_lift_injective divides).eq_iff

/-- The lift's range consists of exactly the residues annihilated by the divisor. -/
theorem divisor_lift_range_iff (divides : divisor ∣ modulus) (value : ZMod modulus) :
    (∃ original : ZMod divisor, divisorLift divides original = value) ↔
      (divisor : ZMod modulus) * value = 0 := by
  constructor
  · rintro ⟨original, rfl⟩
    obtain ⟨integer, rfl⟩ := ZMod.intCast_surjective original
    rw [divisor_lift_intCast]
    calc
      _ = ((divisor * (modulus / divisor) : ℕ) : ZMod modulus) * (integer : ZMod modulus) := by
        simp only [Nat.cast_mul]
        ring
      _ = 0 := by rw [Nat.mul_div_cancel' divides, ZMod.natCast_self, zero_mul]
  · intro annihilated
    have residue_divides : modulus ∣ divisor * value.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using annihilated)
    have factorization : divisor * (modulus / divisor) = modulus := Nat.mul_div_cancel' divides
    have multiplied_divides : divisor * (modulus / divisor) ∣ divisor * value.val := by
      simpa only [factorization] using residue_divides
    have quotient_divides := (Nat.mul_dvd_mul_iff_left (NeZero.pos divisor)).mp multiplied_divides
    refine ⟨((value.val / (modulus / divisor) : ℕ) : ZMod divisor), ?_⟩
    rw [divisor_lift_natCast, ← Nat.cast_mul,
      Nat.mul_div_cancel' quotient_divides, ZMod.natCast_zmod_val]

omit [NeZero modulus] [NeZero divisor] in
/-- Multiplication by a composite residue corresponds to its reduction before lifting. -/
theorem divisor_lift_mul (divides : divisor ∣ modulus)
    (coefficient : ZMod modulus) (value : ZMod divisor) :
    divisorLift divides (ZMod.castHom divides (ZMod divisor) coefficient * value) =
      coefficient * divisorLift divides value := by
  obtain ⟨first, rfl⟩ := ZMod.intCast_surjective coefficient
  obtain ⟨second, rfl⟩ := ZMod.intCast_surjective value
  rw [map_intCast, ← Int.cast_mul, divisor_lift_intCast, divisor_lift_intCast]
  simp only [Int.cast_mul]
  ring

/-- An element of finite additive order has a nonzero prime-order multiple. -/
theorem nonzero_prime_order_multiple (state : Fin 2 → ZMod modulus) (nonzero : state ≠ 0) :
    ∃ prime multiplier : ℕ, prime.Prime ∧ prime ∣ modulus ∧
      multiplier • state ≠ 0 ∧ prime • (multiplier • state) = 0 := by
  have order_positive := addOrderOf_pos state
  have order_not_one : addOrderOf state ≠ 1 := by
    intro one
    exact nonzero (AddMonoid.addOrderOf_eq_one_iff.mp one)
  obtain ⟨prime, prime_is_prime, prime_divides⟩ := Nat.exists_prime_and_dvd order_not_one
  have modulus_kills : modulus • state = 0 := by
    ext index
    simp [nsmul_eq_mul]
  have order_divides := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr modulus_kills
  have prime_order : addOrderOf ((addOrderOf state / prime) • state) = prime :=
    by
      rw [addOrderOf_nsmul, Nat.gcd_eq_right (Nat.div_dvd_of_dvd prime_divides),
        Nat.div_div_self prime_divides (Nat.ne_of_gt order_positive)]
  refine ⟨prime, addOrderOf state / prime, prime_is_prime,
    prime_divides.trans order_divides, ?_, ?_⟩
  · intro zero_multiple
    have one : addOrderOf ((addOrderOf state / prime) • state) = 1 := by rw [zero_multiple]; simp
    exact prime_is_prime.ne_one (prime_order.symm.trans one)
  · simpa only [prime_order] using addOrderOf_nsmul_eq_zero ((addOrderOf state / prime) • state)


/-- The exact finite set of nonzero output coordinates. -/
def outputSupport {Index R : Type*} [Fintype Index] [Zero R] [DecidableEq R]
    (output : Index → R) : Finset Index := Finset.univ.filter (fun index => output index ≠ 0)

/-- Hamming support weight, counting coordinates rather than distinct values. -/
def supportWeight {Index R : Type*} [Fintype Index] [Zero R] [DecidableEq R]
    (output : Index → R) : ℕ := (outputSupport output).card

/-- Multiplying an additive output cannot make a zero coordinate nonzero. -/
theorem output_support_nsmul_subset {Index R : Type*} [Fintype Index]
    [AddMonoid R] [DecidableEq R] (multiplier : ℕ) (output : Index → R) :
    outputSupport (multiplier • output) ⊆ outputSupport output := by
  classical
  intro index member
  simp only [outputSupport, Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  intro zero
  apply member
  simp [zero]

/-- Exact support weight never increases under an additive scalar multiple. -/
theorem support_weight_nsmul_le {Index R : Type*} [Fintype Index]
    [AddMonoid R] [DecidableEq R] (multiplier : ℕ) (output : Index → R) :
    supportWeight (multiplier • output) ≤ supportWeight output :=
  Finset.card_le_card (output_support_nsmul_subset multiplier output)

/-- Lift each coordinate through the same injective additive map. -/
def liftVector {Index : Type*} (divides : divisor ∣ modulus)
    (vector : Index → ZMod divisor) : Index → ZMod modulus :=
  fun index => divisorLift divides (vector index)

/-- The coordinate lift remains injective on vectors of any size. -/
theorem lift_vector_injective {Index : Type*} (divides : divisor ∣ modulus) :
    Function.Injective (liftVector (Index := Index) divides) := by
  intro left right same
  funext index
  exact divisor_lift_injective divides (congrFun same index)

/-- Lifting a vector preserves zero and nonzero exactly. -/
theorem lift_vector_eq_zero_iff {Index : Type*} (divides : divisor ∣ modulus)
    (vector : Index → ZMod divisor) : liftVector divides vector = 0 ↔ vector = 0 := by
  have lift_zero : liftVector (Index := Index) divides 0 = 0 := by ext; simp [liftVector]
  rw [← lift_zero]
  exact (lift_vector_injective divides).eq_iff

/-- Every vector killed by the divisor is the lift of a unique smaller-modulus vector. -/
theorem annihilated_vector_lifts {Index : Type*} (divides : divisor ∣ modulus)
    (vector : Index → ZMod modulus) (annihilated : divisor • vector = 0) :
    ∃ original : Index → ZMod divisor, liftVector divides original = vector := by
  have coordinate : ∀ index, ∃ original : ZMod divisor, divisorLift divides original = vector index := by
    intro index
    apply (divisor_lift_range_iff divides _).mpr
    have zero := congrFun annihilated index
    simpa only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] using zero
  choose original original_eq using coordinate
  exact ⟨original, funext original_eq⟩

/-- Reduce every actual matrix entry modulo the divisor through its canonical ring map. -/
def reduceMatrix {Rows Columns : Type*} (divides : divisor ∣ modulus)
    (matrix : Matrix Rows Columns (ZMod modulus)) : Matrix Rows Columns (ZMod divisor) :=
  matrix.map (ZMod.castHom divides (ZMod divisor))

omit [NeZero modulus] [NeZero divisor] in
/-- Multiplication by the actual matrix commutes with the additive lift and reduction. -/
theorem matrix_lift_vector {Rows Columns : Type*} [Fintype Columns]
    (divides : divisor ∣ modulus) (matrix : Matrix Rows Columns (ZMod modulus))
    (vector : Columns → ZMod divisor) :
    matrix *ᵥ liftVector divides vector = liftVector divides (reduceMatrix divides matrix *ᵥ vector) := by
  ext index
  change (∑ column, matrix index column * divisorLift divides (vector column)) =
    divisorLift divides (∑ column,
      ZMod.castHom divides (ZMod divisor) (matrix index column) * vector column)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro column _
  exact (divisor_lift_mul divides _ _).symm

/-- Lifted output vectors have exactly the same support positions. -/
theorem output_support_lift_vector {Index : Type*} [Fintype Index]
    (divides : divisor ∣ modulus) (vector : Index → ZMod divisor) :
    outputSupport (liftVector divides vector) = outputSupport vector := by
  classical
  ext index
  simp [outputSupport, liftVector, divisor_lift_eq_zero_iff]

/-- The actual composite and reduced matrix outputs have identical weights after lifting. -/
theorem matrix_lift_support_weight {Rows Columns : Type*} [Fintype Rows] [Fintype Columns]
    (divides : divisor ∣ modulus) (matrix : Matrix Rows Columns (ZMod modulus))
    (vector : Columns → ZMod divisor) :
    supportWeight (matrix *ᵥ liftVector divides vector) =
      supportWeight (reduceMatrix divides matrix *ᵥ vector) := by
  rw [matrix_lift_vector]
  exact congrArg Finset.card (output_support_lift_vector divides _)

/-- Every nonzero composite state admits a prime-field difference of no greater output weight. -/
theorem exists_prime_reduction_weight_le {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus))
    (state : Fin 2 → ZMod modulus) (nonzero : state ≠ 0) :
    ∃ prime : ℕ, ∃ _prime_is_prime : prime.Prime, ∃ divides : prime ∣ modulus,
      ∃ reduced : Fin 2 → ZMod prime, reduced ≠ 0 ∧
        supportWeight (reduceMatrix divides matrix *ᵥ reduced) ≤ supportWeight (matrix *ᵥ state) := by
  obtain ⟨prime, multiplier, prime_is_prime, divides, multiple_nonzero, annihilated⟩ :=
    nonzero_prime_order_multiple state nonzero
  let : NeZero prime := ⟨prime_is_prime.ne_zero⟩
  obtain ⟨reduced, same⟩ := annihilated_vector_lifts divides (multiplier • state) annihilated
  refine ⟨prime, prime_is_prime, divides, reduced, ?_, ?_⟩
  · intro reduced_zero
    apply multiple_nonzero
    rw [← same, reduced_zero]
    ext; simp [liftVector]
  · rw [← matrix_lift_support_weight divides matrix reduced, same, Matrix.mulVec_smul]
    exact support_weight_nsmul_le multiplier _


/-- All actual output weights produced by nonzero two-coordinate states. -/
def compositeSupportWeights {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) : Set ℕ :=
  {weight | ∃ state : Fin 2 → ZMod modulus, state ≠ 0 ∧ supportWeight (matrix *ᵥ state) = weight}

/-- The actual minimum, with duplicate/zero codewords retained. -/
noncomputable def minimumCompositeSupport {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) : ℕ := sInf (compositeSupportWeights matrix)

/-- The values of the inner prime-field minima for every prime factor of the modulus. -/
def primeMinimumWeights {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) : Set ℕ :=
  {weight | ∃ prime : ℕ, ∃ _prime_is_prime : prime.Prime, ∃ divides : prime ∣ modulus,
    minimumCompositeSupport (reduceMatrix divides matrix) = weight}

/-- The minimum over prime factors of their actual nonzero-state minimum supports. -/
noncomputable def minimumPrimeSupport {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) : ℕ := sInf (primeMinimumWeights matrix)

omit [NeZero modulus] in
/-- The composite minimum has an actual nonzero-state witness when q>=2. -/
theorem composite_support_weights_nonempty {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) (admitted : 2 ≤ modulus) :
    (compositeSupportWeights matrix).Nonempty := by
  let : Fact (1 < modulus) := ⟨by omega⟩
  have nonzero : (fun _ : Fin 2 => (1 : ZMod modulus)) ≠ 0 := by
    intro zero
    exact one_ne_zero (congrFun zero 0)
  exact ⟨_, (fun _ => 1), nonzero, rfl⟩

omit [NeZero modulus] in
/-- There is an actual prime factor, so the outer minimum is attained. -/
theorem prime_minimum_weights_nonempty {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) (admitted : 2 ≤ modulus) :
    (primeMinimumWeights matrix).Nonempty := by
  obtain ⟨prime, prime_is_prime, divides⟩ := Nat.exists_prime_and_dvd (by omega : modulus ≠ 1)
  exact ⟨_, prime, prime_is_prime, divides, rfl⟩

/-- Exact reduction of minimum support to prime factors, for the full stated matrix domain. -/
theorem minimum_support_eq_prime_minimum {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) (admitted : 2 ≤ modulus) :
    minimumCompositeSupport matrix = minimumPrimeSupport matrix := by
  apply Nat.le_antisymm
  · obtain ⟨prime, prime_is_prime, divides, outer_eq⟩ :=
      Nat.sInf_mem (prime_minimum_weights_nonempty matrix admitted)
    let : NeZero prime := ⟨prime_is_prime.ne_zero⟩
    obtain ⟨reduced, nonzero, inner_eq⟩ :=
      Nat.sInf_mem (composite_support_weights_nonempty (reduceMatrix divides matrix) prime_is_prime.two_le)
    have lifted_nonzero : liftVector divides reduced ≠ 0 :=
      fun zero => nonzero ((lift_vector_eq_zero_iff divides reduced).mp zero)
    have member : supportWeight (matrix *ᵥ liftVector divides reduced) ∈ compositeSupportWeights matrix :=
      ⟨_, lifted_nonzero, rfl⟩
    have bound := Nat.sInf_le member
    rw [matrix_lift_support_weight, inner_eq] at bound
    change minimumCompositeSupport matrix ≤ minimumCompositeSupport (reduceMatrix divides matrix) at bound
    rw [outer_eq] at bound
    exact bound
  · obtain ⟨state, nonzero, inner_eq⟩ :=
      Nat.sInf_mem (composite_support_weights_nonempty matrix admitted)
    obtain ⟨prime, prime_is_prime, divides, reduced, reduced_nonzero, reduced_bound⟩ :=
      exists_prime_reduction_weight_le matrix state nonzero
    have outer_member : minimumCompositeSupport (reduceMatrix divides matrix) ∈ primeMinimumWeights matrix :=
      ⟨prime, prime_is_prime, divides, rfl⟩
    have inner_member : supportWeight (reduceMatrix divides matrix *ᵥ reduced) ∈
        compositeSupportWeights (reduceMatrix divides matrix) := ⟨reduced, reduced_nonzero, rfl⟩
    exact (Nat.sInf_le outer_member).trans ((Nat.sInf_le inner_member).trans (reduced_bound.trans_eq inner_eq))

/-- The composite minimum is realised by a lifted nonzero prime-field state. -/
theorem exists_prime_lift_attaining_minimum {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) (admitted : 2 ≤ modulus) :
    ∃ prime : ℕ, ∃ _prime_is_prime : prime.Prime, ∃ divides : prime ∣ modulus,
      ∃ reduced : Fin 2 → ZMod prime, reduced ≠ 0 ∧ liftVector divides reduced ≠ 0 ∧
        supportWeight (matrix *ᵥ liftVector divides reduced) = minimumCompositeSupport matrix := by
  obtain ⟨prime, prime_is_prime, divides, outer_eq⟩ :=
    Nat.sInf_mem (prime_minimum_weights_nonempty matrix admitted)
  let : NeZero prime := ⟨prime_is_prime.ne_zero⟩
  obtain ⟨reduced, nonzero, inner_eq⟩ :=
    Nat.sInf_mem (composite_support_weights_nonempty (reduceMatrix divides matrix) prime_is_prime.two_le)
  refine ⟨prime, prime_is_prime, divides, reduced, nonzero,
    fun zero => nonzero ((lift_vector_eq_zero_iff divides reduced).mp zero), ?_⟩
  rw [matrix_lift_support_weight, inner_eq]
  change minimumCompositeSupport (reduceMatrix divides matrix) = minimumCompositeSupport matrix
  rw [outer_eq, minimum_support_eq_prime_minimum matrix admitted]
  rfl


omit [NeZero modulus] in
/-- A nonzero witness and a universal lower bound certify an actual minimum. -/
theorem minimum_support_eq_of_certificate {Rows : Type*} [Fintype Rows]
    (matrix : Matrix Rows (Fin 2) (ZMod modulus)) (weight : ℕ)
    (witness : Fin 2 → ZMod modulus) (nonzero : witness ≠ 0)
    (witness_weight : supportWeight (matrix *ᵥ witness) = weight)
    (lower_bound : ∀ state : Fin 2 → ZMod modulus, state ≠ 0 →
      weight ≤ supportWeight (matrix *ᵥ state)) :
    minimumCompositeSupport matrix = weight := by
  apply Nat.le_antisymm
  · exact Nat.sInf_le ⟨witness, nonzero, witness_weight⟩
  · have nonempty : (compositeSupportWeights matrix).Nonempty := ⟨weight, witness, nonzero, witness_weight⟩
    obtain ⟨state, state_nonzero, same⟩ := Nat.sInf_mem nonempty
    have bound := lower_bound state state_nonzero
    rw [same] at bound
    exact bound

/-- A small actual matrix whose weaker prime factor controls the composite minimum. -/
def supportExampleMatrix : Matrix (Fin 3) (Fin 2) (ZMod 6) := !![1, 0; 0, 1; 1, 2]

/-- Exact finite certificates: mod six minimum one, mod two one, mod three two. -/
theorem modulo6_prime_support_example :
    minimumCompositeSupport supportExampleMatrix = 1 ∧
      minimumCompositeSupport (reduceMatrix (by decide : 2 ∣ 6) supportExampleMatrix) = 1 ∧
      minimumCompositeSupport (reduceMatrix (by decide : 3 ∣ 6) supportExampleMatrix) = 2 ∧
      supportWeight (supportExampleMatrix *ᵥ ![0, 3]) = 1 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · apply minimum_support_eq_of_certificate _ 1 ![0, 3] (by decide) (by decide)
    decide
  · apply minimum_support_eq_of_certificate _ 1 ![0, 1] (by decide) (by decide)
    decide
  · apply minimum_support_eq_of_certificate _ 2 ![0, 1] (by decide) (by decide)
    decide

end Continuance.ScheduledRecovery
