import Continuance.NumberOcean.Division
import Continuance.NumberOcean.DualModular
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Word resolution and joint recovery

Source: PUB01, Theorem 5. A state is its canonical integer remainder in
`Fin modulus`. The word is the quotient from one multiplication by `base ^ width`.
-/

namespace Continuance.NumberOcean

/-- The integer represented by the next `width` base digits. -/
def wordValue (modulus base width : ℕ) (state : Fin modulus) : ℕ :=
  emittedQuotient modulus (base ^ width) state.val

/-- The successor after the same `width` digits. -/
def wordSuccessor (modulus base width : ℕ) (state : Fin modulus) : Fin modulus :=
  ⟨successor modulus (base ^ width) state.val,
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) state.isLt)⟩

/-- The source's iterated one-digit update is multiplication by `base ^ width`. -/
theorem successor_iterate_is_power (modulus base width state : ℕ) :
    (successor modulus base)^[width] (successor modulus 1 state) =
      successor modulus (base ^ width) state := by
  induction width with
  | zero => simp [successor]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, successor_composition]
      simp only [pow_succ]
      rw [Nat.mul_comm base (base ^ k)]

/-- On a canonical state, the word successor is the actual `width`-step state. -/
theorem word_successor_is_iterate (modulus base width : ℕ) (state : Fin modulus) :
    (wordSuccessor modulus base width state).val =
      (successor modulus base)^[width] state.val := by
  have hmod : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) state.isLt
  have hcanon : successor modulus 1 state.val = state.val := by
    simp [successor, Nat.mod_eq_of_lt state.isLt]
  rw [← hcanon, successor_iterate_is_power]
  rfl

/-- Quotient and successor together retain the exact original integer product. -/
theorem word_balance (modulus base width : ℕ) (state : Fin modulus) :
    modulus * wordValue modulus base width state +
      (wordSuccessor modulus base width state).val = base ^ width * state.val := by
  exact quotient_remainder_balance modulus (base ^ width) state.val

/-- An attained word recovers the state when its multiplier spans the modulus. -/
theorem word_recover_ceil (modulus multiplier : ℕ) (state : Fin modulus)
    (hspan : modulus ≤ multiplier) :
    state.val = (modulus * emittedQuotient modulus multiplier state.val) ⌈/⌉ multiplier := by
  have hmod : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) state.isLt
  have hmul : 0 < multiplier := lt_of_lt_of_le hmod hspan
  let word := emittedQuotient modulus multiplier state.val
  let remainder := successor modulus multiplier state.val
  have hbalance : modulus * word + remainder = multiplier * state.val :=
    quotient_remainder_balance modulus multiplier state.val
  have hrem : remainder < modulus := successor_is_valid _ _ _ hmod
  apply Nat.le_antisymm
  · by_contra h
    change ¬ state.val ≤ (modulus * word) ⌈/⌉ multiplier at h
    have hlt : (modulus * word) ⌈/⌉ multiplier < state.val := by omega
    have hceil := le_smul_ceilDiv (a := multiplier) (b := modulus * word) hmul
    change modulus * word ≤ multiplier * ((modulus * word) ⌈/⌉ multiplier) at hceil
    have hprod := Nat.mul_le_mul_left multiplier (Nat.succ_le_of_lt hlt)
    simp only [Nat.succ_eq_add_one] at hprod
    nlinarith
  · apply (ceilDiv_le_iff_le_mul hmul).2
    change modulus * word ≤ multiplier * state.val
    omega

/-- When the multiplier spans the modulus, equal words mean equal states. -/
theorem word_injective_of_span (modulus multiplier : ℕ)
    (hspan : modulus ≤ multiplier) :
    Function.Injective (fun state : Fin modulus => emittedQuotient modulus multiplier state.val) := by
  intro first second heq
  change emittedQuotient modulus multiplier first.val =
    emittedQuotient modulus multiplier second.val at heq
  apply Fin.ext
  calc
    first.val = (modulus * emittedQuotient modulus multiplier first.val) ⌈/⌉ multiplier :=
      word_recover_ceil modulus multiplier first hspan
    _ = (modulus * emittedQuotient modulus multiplier second.val) ⌈/⌉ multiplier := by
      rw [heq]
    _ = second.val := (word_recover_ceil modulus multiplier second hspan).symm

/-- If the multiplier is smaller than the modulus, states zero and one collide. -/
theorem word_not_injective_below (modulus multiplier : ℕ)
    (hpositive : 0 < multiplier) (hbelow : multiplier < modulus) :
    ¬ Function.Injective (fun state : Fin modulus => emittedQuotient modulus multiplier state.val) := by
  have hone : 1 < modulus := by omega
  let zero : Fin modulus := ⟨0, by omega⟩
  let one : Fin modulus := ⟨1, hone⟩
  intro hinj
  have heq : emittedQuotient modulus multiplier zero.val =
      emittedQuotient modulus multiplier one.val := by
    simp [zero, one, emittedQuotient, Nat.div_eq_of_lt hbelow]
  have hstates := hinj heq
  have hvalues := congrArg Fin.val hstates
  simp [zero, one] at hvalues

/-- The exact source threshold for injectivity of a width-`k` word. -/
theorem word_injective_iff (modulus base width : ℕ) (hbase : 0 < base) :
    Function.Injective (wordValue modulus base width) ↔ modulus ≤ base ^ width := by
  constructor
  · intro hinj
    by_contra h
    have hbelow : base ^ width < modulus := by omega
    exact (word_not_injective_below modulus (base ^ width) (pow_pos hbase _) hbelow) hinj
  · intro hspan
    exact word_injective_of_span modulus (base ^ width) hspan

/-- The printed recovery formula for an attained word. -/
theorem word_recover_source (modulus base width : ℕ) (state : Fin modulus)
    (hspan : modulus ≤ base ^ width) :
    state.val = (modulus * wordValue modulus base width state) ⌈/⌉ (base ^ width) :=
  word_recover_ceil modulus (base ^ width) state hspan

/-- The word and successor recover a state at every width and positive base. -/
theorem word_successor_recover (modulus base width : ℕ) (state : Fin modulus)
    (hbase : 0 < base) :
    state.val = (modulus * wordValue modulus base width state +
      (wordSuccessor modulus base width state).val) / (base ^ width) := by
  rw [word_balance, Nat.mul_div_cancel_left _ (pow_pos hbase width)]

/-- A family of scalar observations taken simultaneously from one state. -/
def simultaneousReading {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) : ZMod modulus →+ (Fin count → ZMod modulus) where
  toFun state index := (coefficients index : ZMod modulus) * state
  map_zero' := by ext index; simp
  map_add' := by intro first second; ext index; simp [mul_add]

/-- The gcd of the integer coefficients, with the empty family's gcd zero. -/
def coefficientGcd {count : ℕ} (coefficients : Fin count → ℕ) : ℕ :=
  Finset.univ.gcd coefficients

private theorem scalar_zero_iff_dvd {modulus : ℕ} [NeZero modulus]
    (coefficient : ℕ) (state : ZMod modulus) :
    (coefficient : ZMod modulus) * state = 0 ↔
      modulus ∣ coefficient * state.val := by
  have hcast : ((coefficient * state.val : ℕ) : ZMod modulus) =
      (coefficient : ZMod modulus) * state := by
    simp
  rw [← hcast]
  exact ZMod.natCast_eq_zero_iff _ _

/-- Joint zero readings are exactly the zero reading at the coefficient gcd. -/
theorem simultaneous_zero_iff_gcd_zero {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) (state : ZMod modulus) :
    simultaneousReading coefficients state = 0 ↔
      (coefficientGcd coefficients : ZMod modulus) * state = 0 := by
  rw [scalar_zero_iff_dvd]
  have hpoint : simultaneousReading coefficients state = 0 ↔
      ∀ index, (coefficients index : ZMod modulus) * state = 0 := by
    constructor
    · intro h index
      exact congrFun h index
    · intro h
      funext index
      exact h index
  rw [hpoint]
  simp_rw [scalar_zero_iff_dvd]
  have hgcd : (∀ index, modulus ∣ coefficients index * state.val) ↔
      modulus ∣ Finset.univ.gcd (fun index : Fin count =>
        coefficients index * state.val) := by
    simpa using (Finset.dvd_gcd_iff (s := Finset.univ)
      (f := fun index : Fin count => coefficients index * state.val)
      (a := modulus)).symm
  rw [hgcd]
  rw [show (Finset.univ.gcd fun index : Fin count => coefficients index * state.val) =
      coefficientGcd coefficients * state.val from by
        simpa [coefficientGcd] using
          (Finset.gcd_mul_right (s := Finset.univ) (f := coefficients)
            (a := state.val))]

/-- Every joint kernel is exactly the scalar kernel of the coefficient gcd. -/
theorem simultaneous_kernel_eq_gcd {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) :
    (simultaneousReading (modulus := modulus) coefficients).ker =
      (scalarReading (coefficientGcd coefficients : ZMod modulus)).ker := by
  ext state
  exact simultaneous_zero_iff_gcd_zero coefficients state

/-- The number of states giving all-zero readings is the source gcd. -/
theorem simultaneous_kernel_card {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) :
    Nat.card (simultaneousReading (modulus := modulus) coefficients).ker =
      Nat.gcd modulus (coefficientGcd coefficients) := by
  rw [simultaneous_kernel_eq_gcd, scalar_reading_kernel_card, ZMod.val_natCast]
  rw [Nat.gcd_rec modulus (coefficientGcd coefficients % modulus),
    Nat.gcd_rec modulus (coefficientGcd coefficients), Nat.mod_mod]

/-- Every attained simultaneous output has the same exact fibre count. -/
theorem simultaneous_fibre_card {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) (state : ZMod modulus) :
    Nat.card {candidate | simultaneousReading coefficients candidate =
      simultaneousReading coefficients state} =
      Nat.gcd modulus (coefficientGcd coefficients) := by
  calc
    Nat.card {candidate | simultaneousReading coefficients candidate =
        simultaneousReading coefficients state} =
        Nat.card (simultaneousReading (modulus := modulus) coefficients).ker :=
      Nat.card_congr ((simultaneousReading (modulus := modulus) coefficients).fiberEquivKer state)
    _ = Nat.gcd modulus (coefficientGcd coefficients) :=
      simultaneous_kernel_card (modulus := modulus) coefficients

/-- The joint readings resolve every state exactly when the source gcd is one. -/
theorem simultaneous_injective_iff_gcd_one {modulus count : ℕ} [NeZero modulus]
    (coefficients : Fin count → ℕ) :
    Function.Injective (simultaneousReading (modulus := modulus) coefficients) ↔
      Nat.gcd modulus (coefficientGcd coefficients) = 1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← AddSubgroup.card_eq_one,
    simultaneous_kernel_card]

/-- Both word-resolution clauses and the joint-gcd clause of source Theorem 5. -/
theorem word_resolution_and_joint_recovery
    (modulus base width count : ℕ) [NeZero modulus] (hbase : 0 < base)
    (coefficients : Fin count → ℕ) :
    (Function.Injective (wordValue modulus base width) ↔ modulus ≤ base ^ width) ∧
    (∀ state : Fin modulus,
      modulus ≤ base ^ width →
        state.val = (modulus * wordValue modulus base width state) ⌈/⌉
          (base ^ width)) ∧
    (∀ state : Fin modulus,
      state.val = (modulus * wordValue modulus base width state +
        (wordSuccessor modulus base width state).val) / (base ^ width)) ∧
    (∀ state : ZMod modulus,
      Nat.card {candidate | simultaneousReading coefficients candidate =
        simultaneousReading coefficients state} =
        Nat.gcd modulus (coefficientGcd coefficients)) ∧
    (Function.Injective (simultaneousReading (modulus := modulus) coefficients) ↔
      Nat.gcd modulus (coefficientGcd coefficients) = 1) := by
  exact ⟨word_injective_iff modulus base width hbase,
    fun state hspan => word_recover_source modulus base width state hspan,
    fun state => word_successor_recover modulus base width state hbase,
    simultaneous_fibre_card (modulus := modulus) coefficients,
    simultaneous_injective_iff_gcd_one (modulus := modulus) coefficients⟩

end Continuance.NumberOcean
