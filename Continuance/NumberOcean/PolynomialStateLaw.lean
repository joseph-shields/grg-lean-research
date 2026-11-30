import Continuance.NumberOcean.DualModular
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Polynomial state laws

Source: PUB01, Theorem 2. The state space is `ZMod modulus`, which is the
canonical residue space `X_q` in the manuscript. No primality assumption is used.
-/

namespace Continuance.NumberOcean

open Polynomial

variable (modulus : ℕ) [NeZero modulus]

/-- The residue-space version of one state update. -/
def modularSuccessor (root : ℤ) (state : ZMod modulus) : ZMod modulus :=
  (root : ZMod modulus) * state

omit [NeZero modulus] in
/-- Repeating the state update raises its scalar to the same power. -/
theorem modular_successor_iterate (root : ℤ) (steps : ℕ) (state : ZMod modulus) :
    (modularSuccessor modulus root)^[steps] state =
      (root : ZMod modulus) ^ steps * state := by
  induction steps with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [modularSuccessor, pow_succ]
      ring

/-- Apply an integer polynomial to the scalar update, term by term. -/
def polynomialStateLaw (root : ℤ) (P : ℤ[X]) (state : ZMod modulus) : ZMod modulus :=
  P.sum fun degree coefficient =>
    (coefficient : ZMod modulus) *
      ((modularSuccessor modulus root)^[degree] state)

omit [NeZero modulus] in
/-- Every polynomial update is multiplication by its residue at the root. -/
theorem polynomial_state_law_eval (root : ℤ) (P : ℤ[X]) (state : ZMod modulus) :
    polynomialStateLaw modulus root P state =
      ((P.eval root : ℤ) : ZMod modulus) * state := by
  unfold polynomialStateLaw
  simp_rw [modular_successor_iterate]
  change P.sum (fun degree coefficient =>
      (coefficient : ZMod modulus) * ((root : ZMod modulus) ^ degree * state)) =
    (Int.castRingHom (ZMod modulus)) (P.eval root) * state
  rw [← Polynomial.eval₂_at_apply (p := P) (Int.castRingHom (ZMod modulus)) root]
  rw [Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum, Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro degree _
  rfl

omit [NeZero modulus] in
/-- The polynomial action is exactly the scalar reading used for finite counts. -/
theorem polynomial_state_law_as_reading (root : ℤ) (P : ℤ[X]) :
    polynomialStateLaw modulus root P =
      scalarReading ((P.eval root : ℤ) : ZMod modulus) := by
  funext state
  exact polynomial_state_law_eval modulus root P state

/-- Division by the monic linear polynomial gives the integer remainder. -/
theorem polynomial_linear_remainder (root : ℤ) (P : ℤ[X]) :
    P = (X - C root) * (P /ₘ (X - C root)) + C (P.eval root) := by
  have h := Polynomial.modByMonic_add_div P (X - C root)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  rw [add_comm] at h
  exact h.symm

/-- The exact integer normal form, with a canonical remainder `0 ≤ ρ < q`. -/
theorem polynomial_normal_form (root : ℤ) (P : ℤ[X]) :
    ∃ (H : ℤ[X]) (quotient remainder : ℤ),
      0 ≤ remainder ∧ remainder < modulus ∧
      P = (X - C root) * H + C ((modulus : ℤ) * quotient + remainder) := by
  let value := P.eval root
  refine ⟨P /ₘ (X - C root), value / (modulus : ℤ),
    value % (modulus : ℤ), ?_, ?_, ?_⟩
  · exact Int.emod_nonneg _ (by exact_mod_cast (NeZero.ne modulus))
  · exact Int.emod_lt_of_pos _ (by exact_mod_cast (NeZero.pos modulus))
  · have hv : (modulus : ℤ) * (value / (modulus : ℤ)) +
        value % (modulus : ℤ) = value := by
      linear_combination (Int.emod_add_mul_ediv value (modulus : ℤ))
    rw [hv]
    exact polynomial_linear_remainder root P

/-- Expanded normal form with the paper's separate `qC` and `ρ` terms. -/
theorem polynomial_normal_form_expanded (root : ℤ) (P : ℤ[X]) :
    ∃ (H : ℤ[X]) (quotient remainder : ℤ),
      0 ≤ remainder ∧ remainder < modulus ∧
      P = (X - C root) * H + C (modulus : ℤ) * C quotient + C remainder := by
  obtain ⟨H, quotient, remainder, hzero, hlt, hp⟩ :=
    polynomial_normal_form modulus root P
  refine ⟨H, quotient, remainder, hzero, hlt, ?_⟩
  rw [hp, map_add, map_mul]
  ring

omit [NeZero modulus] in
/-- The kernel of evaluation modulo q is exactly `(q, X - β)`. -/
theorem polynomial_eval_kernel (root : ℤ) :
    RingHom.ker ((Int.castRingHom (ZMod modulus)).comp (Polynomial.evalRingHom root)) =
      Ideal.span {C (modulus : ℤ), X - C root} := by
  ext P
  rw [Ideal.mem_span_pair, RingHom.mem_ker]
  constructor
  · intro h
    have hd : (modulus : ℤ) ∣ P.eval root :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    obtain ⟨quotient, hq⟩ := hd
    refine ⟨C quotient, P /ₘ (X - C root), ?_⟩
    calc
      C quotient * C (modulus : ℤ) +
          (P /ₘ (X - C root)) * (X - C root) =
          (X - C root) * (P /ₘ (X - C root)) +
            C ((modulus : ℤ) * quotient) := by
              rw [← C_mul]
              rw [mul_comm quotient, mul_comm (P /ₘ (X - C root)), add_comm]
      _ = P := by rw [← hq]; exact (polynomial_linear_remainder root P).symm
  · rintro ⟨A, B, hP⟩
    rw [← hP]
    simp

/-- Taking the canonical residue does not change the integer gcd with `q`. -/
theorem polynomial_residue_gcd (root : ℤ) (P : ℤ[X]) :
    Nat.gcd modulus ((P.eval root : ℤ) : ZMod modulus).val =
      Int.gcd (modulus : ℤ) (P.eval root) := by
    calc
      Nat.gcd modulus ((P.eval root : ℤ) : ZMod modulus).val =
          Int.gcd (((P.eval root : ℤ) : ZMod modulus).val : ℤ)
            (modulus : ℤ) := by rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
      _ = Int.gcd ((P.eval root) % (modulus : ℤ)) (modulus : ℤ) := by
        rw [ZMod.val_intCast]
      _ = Int.gcd (modulus : ℤ) (P.eval root) := by
        rw [Int.gcd_emod, Int.gcd_comm]

/-- The finite image and kernel sizes, with `g = gcd(q, P(β))`. -/
theorem polynomial_state_counts (root : ℤ) (P : ℤ[X]) :
    Nat.card (scalarReading ((P.eval root : ℤ) : ZMod modulus)).ker =
        Int.gcd (modulus : ℤ) (P.eval root) ∧
      Nat.card (scalarReading ((P.eval root : ℤ) : ZMod modulus)).range =
        modulus / Int.gcd (modulus : ℤ) (P.eval root) := by
  have hg := polynomial_residue_gcd modulus root P
  constructor
  · rw [scalar_reading_kernel_card, hg]
  · rw [scalar_reading_image_card, hg]

/-- The kernel is the cyclic subgroup with step `q/g`. Its order is `g`. -/
theorem scalar_reading_kernel_generator (scalar : ZMod modulus) :
    let g := Nat.gcd modulus scalar.val
    (scalarReading scalar).ker =
      AddSubgroup.zmultiples ((modulus / g : ℕ) : ZMod modulus) := by
  dsimp
  let g := Nat.gcd modulus scalar.val
  let step := modulus / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos modulus)
  have hq : g * step = modulus := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hapos : g ∣ scalar.val := Nat.gcd_dvd_right _ _
  have hsteppos : 0 < step :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos modulus) (Nat.gcd_dvd_left _ _)) hgpos
  have hd : modulus ∣ scalar.val * step := by
    refine ⟨scalar.val / g, ?_⟩
    calc
      scalar.val * step = (g * (scalar.val / g)) * step := by
        rw [Nat.mul_div_cancel' hapos]
      _ = (g * step) * (scalar.val / g) := by ring
      _ = modulus * (scalar.val / g) := by rw [hq]
  have hmem : ((step : ℕ) : ZMod modulus) ∈ (scalarReading scalar).ker := by
    change scalar * (step : ZMod modulus) = 0
    have hz : ((scalar.val * step : ℕ) : ZMod modulus) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
  have hle : AddSubgroup.zmultiples ((step : ℕ) : ZMod modulus) ≤
      (scalarReading scalar).ker := AddSubgroup.zmultiples_le.mpr hmem
  have hstepdvd : step ∣ modulus := by
    rw [← hq]
    exact dvd_mul_left step g
  have horder : addOrderOf ((step : ℕ) : ZMod modulus) = g := by
    rw [ZMod.addOrderOf_coe step (NeZero.ne modulus),
      Nat.gcd_eq_right_iff_dvd.mpr hstepdvd, ← hq]
    exact Nat.mul_div_cancel g hsteppos
  have hcard : Nat.card (scalarReading scalar).ker ≤
      Nat.card (AddSubgroup.zmultiples ((step : ℕ) : ZMod modulus)) := by
    rw [scalar_reading_kernel_card, Nat.card_eq_fintype_card,
      Fintype.card_zmultiples, horder]
  exact (AddSubgroup.eq_of_le_of_card_ge hle hcard).symm

/-- The paper's exact list of canonical kernel states, including zero. -/
theorem scalar_reading_kernel_list (scalar state : ZMod modulus) :
    let g := Nat.gcd modulus scalar.val
    scalar * state = 0 ↔
      ∃ k : ℕ, k < g ∧ state = ((k * (modulus / g) : ℕ) : ZMod modulus) := by
  dsimp
  let g := Nat.gcd modulus scalar.val
  let step := modulus / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos modulus)
  have hq : g * step = modulus := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hsteppos : 0 < step :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos modulus) (Nat.gcd_dvd_left _ _)) hgpos
  have hstepdvd : step ∣ modulus := by
    rw [← hq]
    exact dvd_mul_left step g
  have horder : addOrderOf ((step : ℕ) : ZMod modulus) = g := by
    rw [ZMod.addOrderOf_coe step (NeZero.ne modulus),
      Nat.gcd_eq_right_iff_dvd.mpr hstepdvd, ← hq]
    exact Nat.mul_div_cancel g hsteppos
  have hker := scalar_reading_kernel_generator modulus scalar
  change state ∈ (scalarReading scalar).ker ↔ _
  rw [hker, mem_zmultiples_iff_mem_range_addOrderOf, horder]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, equality⟩
    exact ⟨k, hk, by simpa only [nsmul_eq_mul, Nat.cast_mul] using equality.symm⟩
  · rintro ⟨k, hk, equality⟩
    refine ⟨k, hk, ?_⟩
    simpa only [nsmul_eq_mul, Nat.cast_mul] using equality.symm

/-- The kernel list stated using the manuscript's `gcd(q, P(β))`. -/
theorem polynomial_state_kernel_list (root : ℤ) (P : ℤ[X])
    (state : ZMod modulus) :
    let g := Int.gcd (modulus : ℤ) (P.eval root)
    polynomialStateLaw modulus root P state = 0 ↔
      ∃ k : ℕ, k < g ∧ state = ((k * (modulus / g) : ℕ) : ZMod modulus) := by
  dsimp
  rw [polynomial_state_law_eval]
  have hg := polynomial_residue_gcd modulus root P
  simpa only [hg] using
    (scalar_reading_kernel_list modulus ((P.eval root : ℤ) : ZMod modulus) state)

end Continuance.NumberOcean
