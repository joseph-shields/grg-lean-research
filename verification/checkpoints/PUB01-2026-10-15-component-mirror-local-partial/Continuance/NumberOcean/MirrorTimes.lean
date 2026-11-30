import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Local mirror times

Source: PUB01, Theorem 4. These generic cyclic-group lemmas formalize the
local half-period statement. The global prime-power and CRT assembly is a
separate, still-open bridge.
-/

namespace Continuance.NumberOcean

variable {G : Type*} [Group G]

/-- An element of order `2h` reaches its half-period target exactly at `h` modulo `2h`. -/
theorem half_period_target_times (x : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h) (steps : ℕ) :
    x ^ steps = x ^ h ↔ steps % (2 * h) = h := by
  rw [← horder, pow_inj_mod, horder]
  have hlt : h < 2 * h := by omega
  rw [Nat.mod_eq_of_lt hlt]

/-- If a specified mirror is the half-period target, these are all and only its times. -/
theorem local_mirror_times (x target : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h)
    (hm : x ^ h = target) (steps : ℕ) :
    x ^ steps = target ↔ steps % (2 * h) = h := by
  rw [← hm]
  exact half_period_target_times x h horder hpositive steps

/-- The half-period target is an involution and is different from the identity. -/
theorem half_period_target_nontrivial (x : G) (h : ℕ)
    (horder : orderOf x = 2 * h) (hpositive : 0 < h) :
    (x ^ h) ^ 2 = 1 ∧ x ^ h ≠ 1 := by
  constructor
  · rw [← pow_mul, mul_comm, ← horder, pow_orderOf_eq_one]
  · intro heq
    have hdiv := (orderOf_dvd_iff_pow_eq_one).mpr heq
    rw [horder] at hdiv
    have hlt : h < 2 * h := by omega
    exact (Nat.not_dvd_of_pos_of_lt hpositive hlt) hdiv

/-- The local time rule applied to the actual unit group modulo one component. -/
theorem zmod_unit_mirror_times (modulus : ℕ) [NeZero modulus]
    (base : (ZMod modulus)ˣ) (half : ℕ)
    (horder : orderOf base = 2 * half) (hpositive : 0 < half)
    (hhalf : base ^ half = -1) (steps : ℕ) :
    base ^ steps = -1 ↔ steps % (2 * half) = half :=
  local_mirror_times base (-1) half horder hpositive hhalf steps

/-- The manuscript's modulo-eight warning: order two does not force the mirror. -/
theorem modulo_eight_three_square : (3 : ZMod 8) ^ 2 = 1 := by decide

theorem modulo_eight_three_not_mirror : (3 : ZMod 8) ≠ -1 := by decide

end Continuance.NumberOcean
