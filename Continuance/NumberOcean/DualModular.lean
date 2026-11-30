import Continuance.NumberOcean.QuadraticCarrier
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Commute.Units

/-!
# Exact ambiguity in two simultaneous modular readings

The two readings are taken from the same state. Their common kernel is the
kernel of multiplication by the root difference, with the other coordinate
determined uniquely. Every attained reading has a translate of that kernel.

Source: PUB01, Theorem 11.
-/

namespace Continuance.NumberOcean

variable {modulus : ℕ} [NeZero modulus]

/-- Multiplication by a fixed residue, viewed as an additive map. -/
def scalarReading (scalar : ZMod modulus) : ZMod modulus →+ ZMod modulus where
  toFun state := scalar * state
  map_zero' := mul_zero scalar
  map_add' := mul_add scalar

/-- The image consists of the additive multiples of the scalar. -/
theorem scalar_reading_range (scalar : ZMod modulus) :
    (scalarReading scalar).range = AddSubgroup.zmultiples scalar := by
  ext value
  constructor
  · rintro ⟨state, equality⟩
    refine ⟨(state.val : ℤ), ?_⟩
    simpa [zsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm, scalarReading] using equality
  · rintro ⟨integer, equality⟩
    refine ⟨(integer : ZMod modulus), ?_⟩
    simpa [scalarReading, zsmul_eq_mul, mul_comm] using equality

/-- The scalar image has exactly modulus/gcd(modulus, scalar) elements. -/
theorem scalar_reading_image_card (scalar : ZMod modulus) :
    Nat.card (scalarReading scalar).range = modulus / Nat.gcd modulus scalar.val := by
  classical
  rw [scalar_reading_range, Nat.card_eq_fintype_card, Fintype.card_zmultiples]
  have order := ZMod.addOrderOf_coe scalar.val (NeZero.ne modulus)
  simpa only [ZMod.natCast_zmod_val] using order

/-- The multiplication kernel has exactly gcd(modulus, scalar) elements. -/
theorem scalar_reading_kernel_card (scalar : ZMod modulus) :
    Nat.card (scalarReading scalar).ker = Nat.gcd modulus scalar.val := by
  have balance := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (scalarReading scalar).ker
  have range_card := Nat.card_congr
    (QuotientAddGroup.quotientKerEquivRange (scalarReading scalar)).toEquiv
  rw [range_card, scalar_reading_image_card, Nat.card_eq_fintype_card, ZMod.card] at balance
  have divisor : Nat.gcd modulus scalar.val ∣ modulus := Nat.gcd_dvd_left _ _
  have quotient_positive : 0 < modulus / Nat.gcd modulus scalar.val :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos modulus) divisor)
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos modulus))
  apply Nat.eq_of_mul_eq_mul_left quotient_positive
  rw [← balance]
  exact (Nat.div_mul_cancel divisor).symm

/-- Two scalar readings of the same coefficient pair. -/
def jointReading (firstRoot secondRoot : ZMod modulus) :
    (ZMod modulus × ZMod modulus) →+ (ZMod modulus × ZMod modulus) where
  toFun state := (state.1 + firstRoot * state.2, state.1 + secondRoot * state.2)
  map_zero' := by simp
  map_add' := by
    intro first second
    ext <;> simp [mul_add] <;> ring

/-- The joint kernel is in bijection with the kernel of the root difference. -/
def jointKernelEquiv (firstRoot secondRoot : ZMod modulus) :
    (jointReading firstRoot secondRoot).ker ≃
      (scalarReading (secondRoot - firstRoot)).ker where
  toFun state := ⟨state.val.2, by
    have equality := state.property
    change (state.val.1 + firstRoot * state.val.2,
      state.val.1 + secondRoot * state.val.2) = (0, 0) at equality
    have first := congrArg Prod.fst equality
    have second := congrArg Prod.snd equality
    change (secondRoot - firstRoot) * state.val.2 = 0
    linear_combination second - first⟩
  invFun coordinate := ⟨(-firstRoot * coordinate.val, coordinate.val), by
    have kernel := coordinate.property
    change (secondRoot - firstRoot) * coordinate.val = 0 at kernel
    change (-firstRoot * coordinate.val + firstRoot * coordinate.val,
      -firstRoot * coordinate.val + secondRoot * coordinate.val) = (0, 0)
    apply Prod.ext
    · ring
    · linear_combination kernel⟩
  left_inv state := by
    apply Subtype.ext
    apply Prod.ext
    · have first := congrArg Prod.fst state.property
      change state.val.1 + firstRoot * state.val.2 = 0 at first
      dsimp
      linear_combination -first
    · rfl
  right_inv _ := rfl

/-- The exact number of states indistinguishable from zero under both readings. -/
theorem joint_reading_kernel_card (firstRoot secondRoot : ZMod modulus) :
    Nat.card (jointReading firstRoot secondRoot).ker =
      Nat.gcd modulus (secondRoot - firstRoot).val := by
  rw [Nat.card_congr (jointKernelEquiv firstRoot secondRoot)]
  exact scalar_reading_kernel_card _

/-- Every attained joint reading has the same exact ambiguity count. -/
theorem joint_reading_fibre_card (firstRoot secondRoot : ZMod modulus)
    (state : ZMod modulus × ZMod modulus) :
    Nat.card {candidate | jointReading firstRoot secondRoot candidate =
      jointReading firstRoot secondRoot state} =
        Nat.gcd modulus (secondRoot - firstRoot).val := by
  exact (Nat.card_congr ((jointReading firstRoot secondRoot).fiberEquivKer state)).trans
    (joint_reading_kernel_card firstRoot secondRoot)

/-- Full recovery occurs exactly when the root difference is coprime to the modulus. -/
theorem joint_reading_injective_iff_gcd (firstRoot secondRoot : ZMod modulus) :
    Function.Injective (jointReading firstRoot secondRoot) ↔
      Nat.gcd modulus (secondRoot - firstRoot).val = 1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← AddSubgroup.card_eq_one,
    joint_reading_kernel_card]

/-- A residue is a unit exactly when its representative is coprime to the modulus. -/
theorem residue_is_unit_iff_gcd (residue : ZMod modulus) :
    IsUnit residue ↔ Nat.gcd modulus residue.val = 1 := by
  have criterion := ZMod.isUnit_iff_coprime residue.val modulus
  simpa only [ZMod.natCast_zmod_val, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] using criterion

/-- The root-difference inverse criterion is equivalent to full joint recovery. -/
theorem joint_reading_injective_iff_unit (firstRoot secondRoot : ZMod modulus) :
    Function.Injective (jointReading firstRoot secondRoot) ↔ IsUnit (secondRoot - firstRoot) := by
  rw [joint_reading_injective_iff_gcd, residue_is_unit_iff_gcd]

omit [NeZero modulus] in
/-- Both readings evolve by multiplication by their respective roots. -/
theorem joint_reading_diagonal_update (coefficient root : ZMod modulus)
    (root_equation : root ^ 2 = coefficient * root + 1)
    (state : ZMod modulus × ZMod modulus) :
    jointReading root (coefficient - root) (advance coefficient state) =
      (root * (jointReading root (coefficient - root) state).1,
       (coefficient - root) * (jointReading root (coefficient - root) state).2) := by
  apply Prod.ext
  · change (advance coefficient state).1 + root * (advance coefficient state).2 =
      root * (state.1 + root * state.2)
    exact congrArg Prod.fst (retained_update_is_triangular coefficient root root_equation state)
  · change (advance coefficient state).1 +
        (coefficient - root) * (advance coefficient state).2 =
      (coefficient - root) * (state.1 + (coefficient - root) * state.2)
    exact congrArg Prod.fst (retained_update_is_triangular coefficient (coefficient - root)
        (complementary_root coefficient root root_equation) state)

omit [NeZero modulus] in
/-- The two actual updated readings have the negative of the previous product. -/
theorem joint_reading_product_changes_sign (coefficient root : ZMod modulus)
    (hroot : root ^ 2 = coefficient * root + 1)
    (state : ZMod modulus × ZMod modulus) :
    (jointReading root (coefficient - root) (advance coefficient state)).1 *
      (jointReading root (coefficient - root) (advance coefficient state)).2 =
    -((jointReading root (coefficient - root) state).1 *
      (jointReading root (coefficient - root) state).2) := by
  rw [joint_reading_diagonal_update coefficient root hroot state]
  have hp := complementary_roots_product coefficient root hroot
  calc
    (root * (jointReading root (coefficient - root) state).1) *
        ((coefficient - root) * (jointReading root (coefficient - root) state).2) =
      (root * (coefficient - root)) *
        ((jointReading root (coefficient - root) state).1 *
          (jointReading root (coefficient - root) state).2) := by ring
    _ = _ := by rw [hp]; ring

/-- With a root present, full recovery is also equivalent to the discriminant being a unit. -/
theorem joint_recovery_iff_discriminant_unit (coefficient root : ZMod modulus)
    (root_equation : root ^ 2 = coefficient * root + 1) :
    Function.Injective (jointReading root (coefficient - root)) ↔
      IsUnit (coefficient ^ 2 + 4) := by
  rw [joint_reading_injective_iff_unit,
    ← root_gap_discriminant coefficient root root_equation,
    isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)]

/-- The manuscript's gcd form of the discriminant recovery criterion. -/
theorem joint_recovery_iff_discriminant_gcd (coefficient root : ZMod modulus)
    (root_equation : root ^ 2 = coefficient * root + 1) :
    Function.Injective (jointReading root (coefficient - root)) ↔
      Nat.gcd modulus (coefficient ^ 2 + 4).val = 1 := by
  rw [joint_recovery_iff_discriminant_unit coefficient root root_equation,
    residue_is_unit_iff_gcd]

omit [NeZero modulus] in
/-- The exact modular inverse given in the manuscript recovers both coordinates. -/
theorem modular_dual_recovery (firstRoot secondRoot : ZMod modulus)
    (gap_is_unit : IsUnit (secondRoot - firstRoot))
    (state : ZMod modulus × ZMod modulus) :
    let readings := jointReading firstRoot secondRoot state
    let recoveredSecond := (secondRoot - firstRoot)⁻¹ * (readings.2 - readings.1)
    (readings.1 - firstRoot * recoveredSecond, recoveredSecond) = state := by
  dsimp
  apply Prod.ext
  · exact dual_readings_recover_first firstRoot secondRoot (secondRoot - firstRoot)⁻¹
      (ZMod.inv_mul_of_unit _ gap_is_unit) state
  · exact dual_readings_recover_second firstRoot secondRoot (secondRoot - firstRoot)⁻¹
      (ZMod.inv_mul_of_unit _ gap_is_unit) state

end Continuance.NumberOcean
