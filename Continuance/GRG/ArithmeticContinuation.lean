import Continuance.NumberOcean.Division
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Chebyshev

/-! # GRG T7: exact retained contributions on the reciprocal grid

Source: condensed construction v0.15, T7. The exponent count is proved
for any positive divisor q, hence also every prime power in the source.
The finite-product interchange retains the individual contribution labels.
-/

namespace Continuance.GRG

open scoped BigOperators

def rampExponent (N b q : ℕ) : ℕ := b * N / q - b

theorem ramp_exponent_floor (N b q : ℕ) :
    ⌊(b : ℚ) * ((N : ℚ) / q - 1)⌋₊ = rampExponent N b q := by
  rw [mul_sub, mul_one, ← mul_div_assoc, ← Nat.cast_mul,
    Nat.floor_sub_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
  rfl

theorem ramp_exponent_counts_grid (N b q : ℕ) :
    rampExponent N b q = (Finset.Ioc b (b * N / q)).card := by
  simp [rampExponent]

/-- No loss occurs when finite contributions are counted in the other order. -/
theorem reciprocal_grid_product {Index : Type*} [DecidableEq Index]
    (labels : Finset Index) (value : Index → ℕ) (q : Index → ℕ)
    (N b : ℕ) :
    (∏ i ∈ labels, value i ^ rampExponent N b (q i)) =
      ∏ j ∈ Finset.Ioc b (b * N),
        ∏ i ∈ labels, if j ≤ b * N / q i then value i else 1 := by
  have hsingle : ∀ i ∈ labels,
      value i ^ rampExponent N b (q i) =
        ∏ j ∈ Finset.Ioc b (b * N),
          if j ≤ b * N / q i then value i else 1 := by
    intro i _hi
    rw [← Finset.prod_filter]
    have hfilter : (Finset.Ioc b (b * N)).filter
        (fun j => j ≤ b * N / q i) = Finset.Ioc b (b * N / q i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      have hle := Nat.div_le_self (b * N) (q i)
      omega
    rw [hfilter, Finset.prod_const, ← ramp_exponent_counts_grid]
  calc
    _ = ∏ i ∈ labels, ∏ j ∈ Finset.Ioc b (b * N),
        if j ≤ b * N / q i then value i else 1 := Finset.prod_congr rfl hsingle
    _ = _ := Finset.prod_comm

/-- Exactly the positive powers of each prime that do not exceed N. -/
def primePowerLabels (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Nat.primesLE N).product (Finset.Icc 1 N)).filter
    (fun label => label.1 ^ label.2 ≤ N)

theorem prime_power_lcm_expansion (N n : ℕ) (hnN : n ≤ N) :
    (∏ p ∈ Nat.primesLE N, ∏ h ∈ Finset.Icc 1 (Nat.log p N),
      if p ^ h ≤ n then p else 1) = Nat.lcmUpto n := by
  have hinner : ∀ p ∈ Nat.primesLE N,
      (∏ h ∈ Finset.Icc 1 (Nat.log p N), if p ^ h ≤ n then p else 1) =
        p ^ Nat.log p n := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    rw [← Finset.prod_filter]
    have hfilter : (Finset.Icc 1 (Nat.log p N)).filter (fun h => p ^ h ≤ n) =
        Finset.Icc 1 (Nat.log p n) := by
      ext h
      by_cases hn : n = 0
      · subst n
        simp [Nat.ne_of_gt hprime.pos]
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        have hlog := Nat.log_mono_right (b := p) hnN
        rw [← Nat.le_log_iff_pow_le hprime.one_lt hn]
        omega
    rw [hfilter, Finset.prod_const]
    simp
  calc
    _ = ∏ p ∈ Nat.primesLE N, p ^ Nat.log p n := Finset.prod_congr rfl hinner
    _ = ∏ p ∈ Nat.primesLE n, p ^ Nat.log p n := by
      symm
      apply Finset.prod_subset
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hnN,
          Nat.prime_of_mem_primesLE hp⟩
      · intro p hpN hpn
        have hprime := Nat.prime_of_mem_primesLE hpN
        have hlt : n < p := by
          by_contra h
          exact hpn (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
        simp [Nat.log_of_lt hlt]
    _ = Nat.lcmUpto n := (Nat.lcmUpto_eq_prod_pow_log n).symm

/-- The source's prime-power product, with each (prime, positive exponent)
listed once. Natural division is the exact floor by ramp_exponent_floor. -/
def amplifiedPrimePowerProduct (N b : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE N, ∏ h ∈ Finset.Icc 1 (Nat.log p N),
    p ^ rampExponent N b (p ^ h)

/-- GRG T7's displayed identity, uniformly in the two integer parameters. -/
theorem prime_power_valuation_identity (N b : ℕ) :
    amplifiedPrimePowerProduct N b =
      ∏ j ∈ Finset.Ioc b (b * N), Nat.lcmUpto (b * N / j) := by
  unfold amplifiedPrimePowerProduct
  calc
    _ = ∏ p ∈ Nat.primesLE N, ∏ j ∈ Finset.Ioc b (b * N),
        ∏ h ∈ Finset.Icc 1 (Nat.log p N),
          if j ≤ b * N / p ^ h then p else 1 := by
      apply Finset.prod_congr rfl
      intro p _hp
      exact reciprocal_grid_product (Finset.Icc 1 (Nat.log p N))
        (fun _ => p) (fun h => p ^ h) N b
    _ = ∏ j ∈ Finset.Ioc b (b * N), ∏ p ∈ Nat.primesLE N,
        ∏ h ∈ Finset.Icc 1 (Nat.log p N),
          if j ≤ b * N / p ^ h then p else 1 := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjpos : 0 < j := by have := (Finset.mem_Ioc.mp hj).1; omega
      have hnN : b * N / j ≤ N := by
        apply Nat.div_le_of_le_mul
        have hbj : b ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right N hbj
      rw [← prime_power_lcm_expansion N (b * N / j) hnN]
      apply Finset.prod_congr rfl
      intro p hp
      apply Finset.prod_congr rfl
      intro h _hh
      have hppos : 0 < p ^ h := Nat.pow_pos (Nat.prime_of_mem_primesLE hp).pos
      have heq : (j ≤ b * N / p ^ h) ↔ (p ^ h ≤ b * N / j) := by
        rw [Nat.le_div_iff_mul_le hppos, Nat.le_div_iff_mul_le hjpos, Nat.mul_comm]
      simp only [heq]

theorem real_ramp_exponent_floor (N b q : ℕ) :
    ⌊(b : ℝ) * ((N : ℝ) / q - 1)⌋₊ = rampExponent N b q := by
  rw [mul_sub, mul_one, ← mul_div_assoc, ← Nat.cast_mul,
    Nat.floor_sub_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
  rfl

/-- The normalized floor loss is nonnegative and at most one grid unit. -/
theorem normalized_floor_loss (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a - (⌊b * a⌋₊ : ℝ) / b ∧
      a - (⌊b * a⌋₊ : ℝ) / b ≤ 1 / b := by
  have hlow := Nat.floor_le (mul_nonneg hb.le ha)
  have hhigh := Nat.lt_floor_add_one (b * a)
  have hcancel := div_mul_cancel₀ (⌊b * a⌋₊ : ℝ) (ne_of_gt hb)
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by nlinarith))
  · apply (le_div_iff₀ hb).mpr
    nlinarith

/-- Weighted rounding gives the source's ψ/b bound when the weights are
the prime-power log weights. The hypotheses retain nonnegative ramps/weights. -/
theorem weighted_rounding_bound {Index : Type*}
    (labels : Finset Index) (ramp weight : Index → ℝ) (b : ℝ) (hb : 0 < b)
    (hramp : ∀ i ∈ labels, 0 ≤ ramp i) (hweight : ∀ i ∈ labels, 0 ≤ weight i) :
    0 ≤ ∑ i ∈ labels, (ramp i - (⌊b * ramp i⌋₊ : ℝ) / b) * weight i ∧
      (∑ i ∈ labels, (ramp i - (⌊b * ramp i⌋₊ : ℝ) / b) * weight i) ≤
        (∑ i ∈ labels, weight i) / b := by
  constructor
  · exact Finset.sum_nonneg (fun i hi =>
      mul_nonneg (normalized_floor_loss _ b (hramp i hi) hb).1 (hweight i hi))
  · calc
      _ ≤ ∑ i ∈ labels, (1 / b) * weight i := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_right
          (normalized_floor_loss _ b (hramp i hi) hb).2 (hweight i hi))
      _ = _ := by rw [← Finset.mul_sum]; ring

/-- The actual prime-power ramp/log weights meet the rounding hypotheses. -/
theorem prime_power_rounding_bound (N b : ℕ) (hb : 0 < b) :
    let labels := primePowerLabels N
    let smooth := ∑ label ∈ labels,
      ((N : ℝ) / (label.1 ^ label.2 : ℕ) - 1) * Real.log label.1
    let rounded := ∑ label ∈ labels,
      ((rampExponent N b (label.1 ^ label.2) : ℝ) / b) * Real.log label.1
    let psi := ∑ label ∈ labels, Real.log label.1
    0 ≤ smooth - rounded ∧ smooth - rounded ≤ psi / b := by
  have hramp : ∀ label ∈ primePowerLabels N,
      0 ≤ (N : ℝ) / (label.1 ^ label.2 : ℕ) - 1 := by
    intro label hi
    obtain ⟨hpair, hle⟩ := Finset.mem_filter.mp hi
    have hp := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hpair).1
    have hq : 0 < (label.1 ^ label.2 : ℕ) := Nat.pow_pos hp.pos
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < (label.1 ^ label.2 : ℕ))).mpr
    simpa using (show ((label.1 ^ label.2 : ℕ) : ℝ) ≤ N by exact_mod_cast hle)
  have hweight : ∀ label ∈ primePowerLabels N, 0 ≤ Real.log (label.1 : ℝ) := by
    intro label hi
    obtain ⟨hpair, _⟩ := Finset.mem_filter.mp hi
    have hp := Nat.prime_of_mem_primesLE (Finset.mem_product.mp hpair).1
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  have h := weighted_rounding_bound (primePowerLabels N)
    (fun label => (N : ℝ) / (label.1 ^ label.2 : ℕ) - 1)
    (fun label => Real.log label.1) b (by exact_mod_cast hb) hramp hweight
  simp_rw [real_ramp_exponent_floor, sub_mul, Finset.sum_sub_distrib] at h
  simpa only [sub_mul, Finset.sum_sub_distrib] using h

end Continuance.GRG
