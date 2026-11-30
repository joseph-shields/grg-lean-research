import Continuance.NumberOcean.MirrorTimes
import Continuance.NumberOcean.ShellCycles
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Local mirror reachability and printed examples

Source: frozen PUB01 lines 224–226. These statements supplement Theorem 4.
-/

set_option linter.style.haveILetI false

namespace Continuance.NumberOcean
theorem binary_mod_three_order : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 3)) = 2 := by
  apply (orderOf_eq_iff (by decide : 0 < 2)).2
  constructor
  · apply Units.ext; decide
  · intro m hm hmpos
    interval_cases m
    all_goals intro h
    all_goals have hv := congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3)) h
    all_goals simp [ZMod.coe_unitOfCoprime] at hv
    all_goals revert hv
    all_goals decide
theorem binary_mod_five_order : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)) = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < 4)).2
  constructor
  · apply Units.ext; decide
  · intro m hm hmpos
    interval_cases m
    all_goals intro h
    all_goals have hv := congrArg (fun u : (ZMod 5)ˣ => (u : ZMod 5)) h
    all_goals simp [ZMod.coe_unitOfCoprime] at hv
    all_goals revert hv
    all_goals decide
theorem quinary_mod_three_order : orderOf (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 3)) = 2 := by
  apply (orderOf_eq_iff (by decide : 0 < 2)).2
  constructor
  · apply Units.ext; decide
  · intro m hm hmpos
    interval_cases m
    all_goals intro h
    all_goals have hv := congrArg (fun u : (ZMod 3)ˣ => (u : ZMod 3)) h
    all_goals simp [ZMod.coe_unitOfCoprime] at hv
    all_goals revert hv
    all_goals decide
theorem quinary_mod_seven_order : orderOf (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 7)) = 6 := by
  apply (orderOf_eq_iff (by decide : 0 < 6)).2
  constructor
  · apply Units.ext; decide
  · intro m hm hmpos
    interval_cases m
    all_goals intro h
    all_goals have hv := congrArg (fun u : (ZMod 7)ˣ => (u : ZMod 7)) h
    all_goals simp [ZMod.coe_unitOfCoprime] at hv
    all_goals revert hv
    all_goals decide
/-- The even local order in the manuscript's modulus-eight counterexample. -/
theorem modulo_eight_three_order :
    orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 8)) = 2 := by
  apply orderOf_eq_prime (by
    apply Units.ext
    exact modulo_eight_three_square) (by
    intro h
    have hv := congrArg (fun u : (ZMod 8)ˣ => (u : ZMod 8)) h
    exact (by decide : (3 : ZMod 8) ≠ 1) (by simpa [ZMod.coe_unitOfCoprime] using hv))

theorem quinary_twentyone_mirror : (5 : ZMod 21) ^ 3 = -1 := by decide


private theorem cyclic_involution_unique {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [IsCyclic G] (a b : G)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  by_contra h
  have hs : ({1, a, b} : Finset G).card = 3 := by
    simp [ha1, hb1, h, eq_comm]
  have hsub : ({1, a, b} : Finset G) ⊆ Finset.univ.filter (fun x => x ^ 2 = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb]
  have hc := Finset.card_le_card hsub
  have htwo := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by decide : 0 < 2)
  omega

theorem odd_prime_power_even_order_reaches_mirror
    (p exponent base : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hexponent : 0 < exponent) (hcoprime : Nat.Coprime base (p ^ exponent))
    (heven : Even (orderOf (ZMod.unitOfCoprime base hcoprime))) :
    ∃ steps : ℕ, (base : ZMod (p ^ exponent)) ^ steps = -1 := by
  have hmod : 2 < p ^ exponent := by
    have hthree : 3 ≤ p := by have := hp.two_le; omega
    exact lt_of_lt_of_le (by decide : 2 < 3) (le_trans hthree
      (Nat.le_self_pow hexponent.ne' p))
  haveI : NeZero (p ^ exponent) := ⟨by omega⟩
  haveI : IsCyclic (ZMod (p ^ exponent))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp2 exponent
  let unit := ZMod.unitOfCoprime base hcoprime
  obtain ⟨half, horder⟩ := heven
  have horder' : orderOf unit = 2 * half := by simpa [unit, two_mul] using horder
  have hpositive : 0 < half := by
    have := orderOf_pos unit
    omega
  have hhalf := half_period_target_nontrivial unit half horder' hpositive
  have hne : (-1 : (ZMod (p ^ exponent))ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : ZMod (p ^ exponent)) = 1 := by
      simpa using congrArg (fun u : (ZMod (p ^ exponent))ˣ => (u : ZMod (p ^ exponent))) h
    rcases ZMod.neg_one_eq_one_iff.mp hv with h | h <;> omega
  have hmatch : unit ^ half = -1 :=
    cyclic_involution_unique (unit ^ half) (-1) hhalf.1 (by simp) hhalf.2 hne
  refine ⟨half, ?_⟩
  have hv := congrArg (fun u : (ZMod (p ^ exponent))ˣ => (u : ZMod (p ^ exponent))) hmatch
  simpa [unit, ZMod.coe_unitOfCoprime] using hv

theorem shell_mirror_iff_reduced_modulus (modulus base shell steps : ℕ) [NeZero modulus]
    (state : ZMod modulus) (hstate : state ∈ stateShell modulus shell) :
    (modularSuccessor modulus (base : ℤ))^[steps] state = -state ↔
      (base : ZMod shell) ^ steps = -1 := by
  rw [modular_successor_iterate]
  have hord : addOrderOf state = shell := by
    have h := state_shell_eq_add_order_filter modulus shell
    rw [h] at hstate
    exact (Finset.mem_filter.mp hstate).2
  have hzero : (base : ZMod modulus) ^ steps * state = -state ↔
      ((base ^ steps + 1 : ℕ) : ZMod modulus) * state = 0 := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [add_mul, one_mul, add_eq_zero_iff_eq_neg]
  simp only [Int.cast_natCast]
  rw [hzero, ← nsmul_eq_mul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]
  exact (modular_mirror_iff_dvd shell base steps).symm

theorem binary_fifteen_no_mirror (steps : ℕ) : (2 : ZMod 15) ^ steps ≠ -1 := by
  have hperiod : (2 : ZMod 15) ^ 4 = 1 := by decide
  have hsmall : ∀ n : Fin 4, (2 : ZMod 15) ^ n.val ≠ -1 := by decide
  have hpow : (2 : ZMod 15) ^ steps = (2 : ZMod 15) ^ (steps % 4) := by
    conv_lhs => rw [← Nat.mod_add_div steps 4]
    simp [pow_add, pow_mul, hperiod]
  rw [hpow]
  exact hsmall ⟨steps % 4, Nat.mod_lt _ (by decide)⟩

/-- All powers, not merely the first power, miss seven modulo eight. -/
theorem modulo_eight_three_no_mirror (steps : ℕ) :
    (3 : ZMod 8) ^ steps ≠ -1 := by
  have hsmall : ∀ n : Fin 2, (3 : ZMod 8) ^ n.val ≠ -1 := by decide
  have hpow : (3 : ZMod 8) ^ steps = (3 : ZMod 8) ^ (steps % 2) := by
    conv_lhs => rw [← Nat.mod_add_div steps 2]
    simp [pow_add, pow_mul, modulo_eight_three_square]
  rw [hpow]
  exact hsmall ⟨steps % 2, Nat.mod_lt _ (by decide)⟩

/-- At modulus two, additive reflection fixes every state. -/
theorem modulo_two_self_mirror (state : ZMod 2) : -state = state := by
  exact CharTwo.neg_eq state

end Continuance.NumberOcean
