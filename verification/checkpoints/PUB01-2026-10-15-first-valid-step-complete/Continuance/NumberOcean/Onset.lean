import Continuance.NumberOcean.PolynomialStateLaw
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Floor.Div

/-!
# First-valid-step arithmetic

Source: PUB01, Theorem 3. This module starts with the exact divisibility and
prime-support parts of the criterion; the source's least-step valuation formula
is kept as a separate obligation until formally proved.
-/

namespace Continuance.NumberOcean

open Polynomial

/-- Cancel exactly the part of the modulus already present in `a`. -/
theorem divisibility_after_gcd (modulus a b : ℕ) (hmod : 0 < modulus) :
    modulus ∣ a * b ↔ modulus / Nat.gcd modulus a ∣ b := by
  let g := Nat.gcd modulus a
  let reducedModulus := modulus / g
  let reducedA := a / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hmod
  have hmodsplit : g * reducedModulus = modulus :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hasplit : g * reducedA = a :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : reducedModulus.Coprime reducedA :=
    Nat.coprime_div_gcd_div_gcd hgpos
  constructor
  · intro h
    have hred : reducedModulus ∣ reducedA * b := by
      have hmul : g * reducedModulus ∣ g * (reducedA * b) := by
        simpa only [hmodsplit, ← mul_assoc, hasplit] using h
      exact (Nat.mul_dvd_mul_iff_left hgpos).mp hmul
    exact hcop.dvd_of_dvd_mul_left hred
  · rintro ⟨k, hk⟩
    refine ⟨reducedA * k, ?_⟩
    calc
      a * b = (g * reducedA) * (reducedModulus * k) := by
        rw [hasplit, ← hk]
      _ = (g * reducedModulus) * (reducedA * k) := by ring
      _ = modulus * (reducedA * k) := by rw [hmodsplit]

/-- Prime support exactly characterizes whether some update power can absorb a divisor. -/
theorem onset_prime_support (required base : ℕ)
    (hrequired : required ≠ 0) (hbase : base ≠ 0) :
    (∃ steps : ℕ, required ∣ base ^ steps) ↔
      required.primeFactors ⊆ base.primeFactors :=
  Nat.exists_dvd_pow_iff hrequired hbase

/-- Once a required divisor divides one power, it divides every later power. -/
theorem onset_persists (required base steps later : ℕ)
    (hdiv : required ∣ base ^ steps) (hlater : steps ≤ later) :
    required ∣ base ^ later := by
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hlater
  rw [pow_add]
  exact dvd_mul_of_dvd_left hdiv _

/-- The source comparison along a trajectory is a natural-number divisibility test. -/
theorem polynomial_onset_divisibility (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) (state : ZMod modulus) (steps : ℕ) :
    let coefficient := ((P.eval (base : ℤ) : ℤ) : ZMod modulus).val
    polynomialStateLaw modulus (base : ℤ) P
        ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0 ↔
      modulus / Nat.gcd modulus (coefficient * state.val) ∣ base ^ steps := by
  dsimp
  rw [polynomial_state_law_eval, modular_successor_iterate]
  simp only [Int.cast_natCast]
  have hcast :
      (((((P.eval (base : ℤ) : ℤ) : ZMod modulus).val * state.val) *
          base ^ steps : ℕ) : ZMod modulus) =
        ((P.eval (base : ℤ) : ℤ) : ZMod modulus) *
          ((base : ZMod modulus) ^ steps * state) := by
    simp only [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
    ring
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  exact divisibility_after_gcd modulus
    (((P.eval (base : ℤ) : ℤ) : ZMod modulus).val * state.val)
    (base ^ steps) (NeZero.pos modulus)

/-- The representative product has the same gcd as the source integer product. -/
theorem onset_source_gcd (modulus : ℕ) [NeZero modulus]
    (value : ℤ) (state : ZMod modulus) :
    Int.gcd (modulus : ℤ) (value * state.val) =
      Nat.gcd modulus ((value : ZMod modulus).val * state.val) := by
  have hz : ((value * state.val : ℤ) : ZMod modulus) =
      ((((value : ZMod modulus).val * state.val : ℕ) : ℤ) : ZMod modulus) := by
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  have hm := (ZMod.intCast_eq_intCast_iff' (value * state.val)
    (((value : ZMod modulus).val * state.val : ℕ) : ℤ) modulus).mp hz
  calc
    Int.gcd (modulus : ℤ) (value * state.val) =
        Int.gcd (value * state.val) (modulus : ℤ) := by rw [Int.gcd_comm]
    _ = Int.gcd ((value * state.val) % (modulus : ℤ)) (modulus : ℤ) := by
      rw [Int.gcd_emod]
    _ = Int.gcd (((((value : ZMod modulus).val * state.val : ℕ) : ℤ) %
        (modulus : ℤ))) (modulus : ℤ) := by rw [hm]
    _ = Int.gcd (((value : ZMod modulus).val * state.val : ℕ) : ℤ)
        (modulus : ℤ) := by rw [Int.gcd_emod]
    _ = Nat.gcd modulus ((value : ZMod modulus).val * state.val) := by
      rw [Int.gcd_natCast_natCast, Nat.gcd_comm]

/-- The exact source quotient `q/gcd(q,P(β)r)` controls each trajectory step. -/
theorem polynomial_onset_source_divisibility (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) (state : ZMod modulus) (steps : ℕ) :
    polynomialStateLaw modulus (base : ℤ) P
        ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0 ↔
      modulus / Int.gcd (modulus : ℤ)
        (P.eval (base : ℤ) * (state.val : ℤ)) ∣ base ^ steps := by
  have hcore := polynomial_onset_divisibility modulus base P state steps
  dsimp at hcore
  rw [← onset_source_gcd modulus (P.eval (base : ℤ)) state] at hcore
  exact hcore

/-- For a positive base, prime support decides whether the comparison ever holds. -/
theorem polynomial_onset_exists_iff_prime_support (modulus base : ℕ) [NeZero modulus]
    (hbase : 0 < base) (P : ℤ[X]) (state : ZMod modulus) :
    let required := modulus /
      Nat.gcd modulus (((P.eval (base : ℤ) : ℤ) : ZMod modulus).val * state.val)
    (∃ steps : ℕ,
      polynomialStateLaw modulus (base : ℤ) P
        ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0) ↔
      required.primeFactors ⊆ base.primeFactors := by
  dsimp
  simp_rw [polynomial_onset_divisibility]
  have hrequired : modulus /
      Nat.gcd modulus (((P.eval (base : ℤ) : ℤ) : ZMod modulus).val * state.val) ≠ 0 := by
    have hgpos := Nat.gcd_pos_of_pos_left
      (((P.eval (base : ℤ) : ℤ) : ZMod modulus).val * state.val)
      (NeZero.pos modulus)
    exact Nat.ne_of_gt (Nat.div_pos
      (Nat.le_of_dvd (NeZero.pos modulus) (Nat.gcd_dvd_left _ _)) hgpos)
  exact onset_prime_support _ base hrequired hbase.ne'

/-- After a polynomial comparison becomes true, every later update also satisfies it. -/
theorem polynomial_onset_persists (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) (state : ZMod modulus) (steps later : ℕ)
    (hvalid : polynomialStateLaw modulus (base : ℤ) P
      ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0)
    (hlater : steps ≤ later) :
    polynomialStateLaw modulus (base : ℤ) P
      ((modularSuccessor modulus (base : ℤ))^[later] state) = 0 := by
  have hvalid' := (polynomial_onset_divisibility modulus base P state steps).mp hvalid
  exact (polynomial_onset_divisibility modulus base P state later).mpr
    (onset_persists _ base steps later hvalid' hlater)

/-- The least possible exponent is the maximum of the primewise ceiling ratios. -/
def firstDividingExponent (required base : ℕ) : ℕ :=
  required.primeFactors.sup fun prime =>
    required.factorization prime ⌈/⌉ base.factorization prime

/-- Under the prime-support condition, the source maximum is the exact threshold. -/
theorem first_dividing_exponent_criterion (required base steps : ℕ)
    (hrequired : required ≠ 0) (hbase : base ≠ 0)
    (hsupport : required.primeFactors ⊆ base.primeFactors) :
    required ∣ base ^ steps ↔ firstDividingExponent required base ≤ steps := by
  rw [← Nat.factorization_le_iff_dvd hrequired (pow_ne_zero _ hbase),
    Nat.factorization_pow]
  unfold firstDividingExponent
  constructor
  · intro hfac
    apply Finset.sup_le
    intro prime hp
    have hpositive : 0 < base.factorization prime := by
      have hmem := hsupport hp
      exact Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization,
        Finsupp.mem_support_iff] using hmem)
    apply (ceilDiv_le_iff_le_mul hpositive).mpr
    simpa [Finsupp.nsmul_apply, mul_comm] using hfac prime
  · intro hmax prime
    by_cases hp : prime ∈ required.primeFactors
    · have hpositive : 0 < base.factorization prime := by
        have hmem := hsupport hp
        exact Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization,
          Finsupp.mem_support_iff] using hmem)
      have hceil : required.factorization prime ⌈/⌉ base.factorization prime ≤
          steps := (Finset.le_sup hp).trans hmax
      have hpoint := (ceilDiv_le_iff_le_mul hpositive).mp hceil
      simpa [Finsupp.nsmul_apply, mul_comm] using hpoint
    · have hz : required.factorization prime = 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
      simp [hz, Finsupp.nsmul_apply]

/-- The source divisor, using the integer polynomial evaluation and canonical state. -/
def sourceOnsetDivisor (modulus base : ℕ) (P : ℤ[X]) (state : ZMod modulus) : ℕ :=
  modulus / Int.gcd (modulus : ℤ) (P.eval (base : ℤ) * (state.val : ℤ))

/-- The source divisor is positive whenever the modulus is positive. -/
theorem source_onset_divisor_pos (modulus base : ℕ) [NeZero modulus]
    (P : ℤ[X]) (state : ZMod modulus) :
    0 < sourceOnsetDivisor modulus base P state := by
  unfold sourceOnsetDivisor
  rw [onset_source_gcd]
  exact Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos modulus) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos modulus))

/-- The source prime-support test is necessary and sufficient for any onset. -/
theorem polynomial_first_valid_step_exists (modulus base : ℕ) [NeZero modulus]
    (hbase : 0 < base) (P : ℤ[X]) (state : ZMod modulus) :
    (∃ steps : ℕ,
      polynomialStateLaw modulus (base : ℤ) P
        ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0) ↔
      (sourceOnsetDivisor modulus base P state).primeFactors ⊆
        base.primeFactors := by
  simp_rw [polynomial_onset_source_divisibility]
  exact onset_prime_support _ base
    (Nat.ne_of_gt (source_onset_divisor_pos modulus base P state)) hbase.ne'

/-- The printed primewise maximum is the first valid step, when one exists. -/
theorem polynomial_first_valid_step_threshold (modulus base : ℕ) [NeZero modulus]
    (hbase : 0 < base) (P : ℤ[X]) (state : ZMod modulus)
    (hsupport : (sourceOnsetDivisor modulus base P state).primeFactors ⊆
      base.primeFactors) (steps : ℕ) :
    polynomialStateLaw modulus (base : ℤ) P
        ((modularSuccessor modulus (base : ℤ))^[steps] state) = 0 ↔
      firstDividingExponent (sourceOnsetDivisor modulus base P state) base ≤ steps := by
  rw [polynomial_onset_source_divisibility]
  exact first_dividing_exponent_criterion _ base steps
    (Nat.ne_of_gt (source_onset_divisor_pos modulus base P state)) hbase.ne' hsupport

/-- The empty primewise maximum is zero, so an already-valid comparison starts at step zero. -/
theorem first_dividing_exponent_one (base : ℕ) :
    firstDividingExponent 1 base = 0 := by
  simp [firstDividingExponent]

end Continuance.NumberOcean
