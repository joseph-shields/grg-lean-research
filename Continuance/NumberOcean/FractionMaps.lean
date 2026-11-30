import Continuance.NumberOcean.WordArithmetic
import Continuance.NumberOcean.PolynomialStateLaw
import Continuance.NumberOcean.DualModular
import Mathlib.Data.Rat.Floor

/-! # Normalized rational fractions, projections, and additive residue maps

Source: frozen PUB01 lines 232–239. The fraction coordinate and modular state
factor are represented separately; the former is rational, the latter is ZMod.
-/

namespace Continuance.NumberOcean

/-- The source fraction represented by a canonical remainder. -/
def normalizedFraction (modulus state : ℕ) : ℚ := (state : ℚ) / modulus

/-- Canonical remainders represent fractions in the fundamental interval. -/
theorem normalized_fraction_mem_Ico (modulus state : ℕ)
    (hmodulus : 0 < modulus) (hstate : state < modulus) :
    normalizedFraction modulus state ∈ Set.Ico (0 : ℚ) 1 := by
  constructor
  · exact div_nonneg (by positivity) (by positivity)
  · apply (div_lt_one (by exact_mod_cast hmodulus)).2
    exact_mod_cast hstate

/-- The canonical fraction is its own representative modulo integer shifts. -/
theorem normalized_fraction_canonical (modulus state : ℕ)
    (hmodulus : 0 < modulus) (hstate : state < modulus) :
    Int.fract (normalizedFraction modulus state) =
      normalizedFraction modulus state :=
  Int.fract_eq_self.mpr (normalized_fraction_mem_Ico modulus state hmodulus hstate)

/-- Two rational coordinates represent the same Q/Z class exactly when they
    differ by an integer. -/
theorem rational_fraction_class_iff (first second : ℚ) :
    Int.fract first = Int.fract second ↔
      ∃ integer : ℤ, first - second = integer :=
  Int.fract_eq_fract

/-- The fractional part of beta x is the normalized next state. -/
theorem normalized_update (modulus base state : ℕ) :
    Int.fract ((base : ℚ) * normalizedFraction modulus state) =
      normalizedFraction modulus (successor modulus base state) := by
  rw [normalizedFraction, normalizedFraction]
  rw [← mul_div_assoc, ← Nat.cast_mul]
  simpa [successor] using (Int.fract_div_natCast_eq_div_natCast_mod (m := base * state) (n := modulus) (k := ℚ))

/-- The emitted digit is exactly the floor of beta x. -/
theorem normalized_digit (modulus base state : ℕ) :
    ⌊(base : ℚ) * normalizedFraction modulus state⌋ =
      (emittedQuotient modulus base state : ℤ) := by
  rw [normalizedFraction, ← mul_div_assoc, ← Nat.cast_mul]
  simpa [emittedQuotient] using (Rat.floor_natCast_div_natCast (base * state) modulus)

/-- Scaling numerator and denominator leaves their rational value unchanged. -/
theorem normalized_scale (modulus state scale : ℕ) (hscale : 0 < scale) :
    normalizedFraction (scale * modulus) (scale * state) = normalizedFraction modulus state := by
  unfold normalizedFraction
  push_cast
  have hs : (scale : ℚ) ≠ 0 := by exact_mod_cast hscale.ne'
  field_simp

/-- One update of a scaled remainder is the scaled original update. -/
theorem scaled_successor (modulus base state scale : ℕ) :
    successor (scale * modulus) base (scale * state) =
      scale * successor modulus base state := by
  unfold successor
  simpa only [mul_left_comm, mul_assoc] using Nat.mul_mod_mul_left scale (base * state) modulus

/-- Scaling both integers preserves the emitted digit. -/
theorem scaled_digit (modulus base state scale : ℕ) (hscale : 0 < scale) :
    emittedQuotient (scale * modulus) base (scale * state) =
      emittedQuotient modulus base state := by
  unfold emittedQuotient
  simpa only [mul_left_comm, mul_assoc] using Nat.mul_div_mul_left (base * state) modulus hscale

/-- Every retained remainder scales along the whole trajectory. -/
theorem scaled_remainder_path (modulus base state scale steps : ℕ) :
    (successor (scale * modulus) base)^[steps] (scale * state) =
      scale * (successor modulus base)^[steps] state := by
  induction steps with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact scaled_successor modulus base _ scale

/-- The digit stream agrees at every step after a common positive scaling. -/
theorem scaled_digit_stream (modulus base state scale steps : ℕ)
    (hscale : 0 < scale) :
    emittedQuotient (scale * modulus) base
      ((successor (scale * modulus) base)^[steps] (scale * state)) =
    emittedQuotient modulus base ((successor modulus base)^[steps] state) := by
  rw [scaled_remainder_path]
  exact scaled_digit modulus base _ scale hscale

/-- Divisor reduction acts on the normalized rational coordinate by q/d. -/
theorem divisor_fraction_projection (modulus divisor state : ℕ)
    (hmodulus : 0 < modulus) (hdiv : divisor ∣ modulus) :
    normalizedFraction divisor (state % divisor) =
      Int.fract (((modulus / divisor : ℕ) : ℚ) *
        normalizedFraction modulus state) := by
  have hdpos : 0 < divisor := Nat.pos_of_dvd_of_pos hdiv hmodulus
  have hq : modulus = (modulus / divisor) * divisor := (Nat.div_mul_cancel hdiv).symm
  rw [hq]
  have hquotpos : 0 < modulus / divisor := Nat.div_pos (Nat.le_of_dvd hmodulus hdiv) hdpos
  rw [Nat.mul_div_cancel (modulus / divisor) hdpos]
  simp only [normalizedFraction]
  have hd : (divisor : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hk : ((modulus / divisor : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hquotpos.ne'
  have hinside : ((modulus / divisor : ℕ) : ℚ) *
      ((state : ℚ) / ((modulus / divisor * divisor : ℕ) : ℚ)) =
      (state : ℚ) / divisor := by
    push_cast
    field_simp
  rw [hinside, Int.fract_div_natCast_eq_div_natCast_mod]

/-- The canonical reduction homomorphism intertwines the two updates. -/
theorem divisor_projection_commutes (modulus divisor base : ℕ)
    (hdiv : divisor ∣ modulus) (state : ZMod modulus) :
    ZMod.castHom hdiv (ZMod divisor)
        (modularSuccessor modulus (base : ℤ) state) =
      modularSuccessor divisor (base : ℤ)
        (ZMod.castHom hdiv (ZMod divisor) state) := by
  simp [modularSuccessor, map_mul]

/-- The ring projection sends a source residue to its canonical remainder mod d. -/
theorem divisor_projection_on_remainder (modulus divisor state : ℕ)
    (hdiv : divisor ∣ modulus) :
    ZMod.castHom hdiv (ZMod divisor) (state : ZMod modulus) =
      (state % divisor : ZMod divisor) := by
  simp

/-- Reduction to a divisor can change the fraction represented by a state. -/
theorem divisor_projection_changes_fraction_example :
    normalizedFraction 6 1 ≠ normalizedFraction 3 (1 % 3) := by
  norm_num [normalizedFraction]

private def integerScalarMap (divisor : ℕ) (u : ZMod divisor) : ℤ →+ ZMod divisor where
  toFun n := (n : ZMod divisor) * u
  map_zero' := by simp
  map_add' := by intro x y; simp [add_mul]

private def additiveMapOfImage (modulus divisor : ℕ) (u : ZMod divisor)
    (h : (modulus : ZMod divisor) * u = 0) : ZMod modulus →+ ZMod divisor :=
  ZMod.lift modulus ⟨integerScalarMap divisor u, by simpa [integerScalarMap] using h⟩

private theorem additive_map_formula (modulus divisor : ℕ)
    (F : ZMod modulus →+ ZMod divisor) (n : ℤ) :
    F (n : ZMod modulus) = (n : ZMod divisor) * F 1 := by
  calc
    F (n : ZMod modulus) = F (n • (1 : ZMod modulus)) := by simp
    _ = n • F 1 := map_zsmul F n 1
    _ = (n : ZMod divisor) * F 1 := by simp [zsmul_eq_mul]

private theorem additive_map_image_valid (modulus divisor : ℕ)
    (F : ZMod modulus →+ ZMod divisor) :
    (modulus : ZMod divisor) * F 1 = 0 := by
  have h := additive_map_formula modulus divisor F modulus
  simpa using h.symm

private theorem additive_map_of_image_apply (modulus divisor : ℕ) (u : ZMod divisor)
    (h : (modulus : ZMod divisor) * u = 0) (n : ℤ) :
    additiveMapOfImage modulus divisor u h (n : ZMod modulus) = (n : ZMod divisor) * u := by
  exact ZMod.lift_coe _ _ _

/-- Additive maps are exactly the possible images of one annihilated by q. -/
noncomputable def additiveMapImageEquiv (modulus divisor : ℕ) :
    (ZMod modulus →+ ZMod divisor) ≃
      {u : ZMod divisor // (modulus : ZMod divisor) * u = 0} where
  toFun F := ⟨F 1, additive_map_image_valid modulus divisor F⟩
  invFun u := additiveMapOfImage modulus divisor u.val u.property
  left_inv F := by
    apply AddMonoidHom.ext
    intro state
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective state
    rw [additive_map_of_image_apply, additive_map_formula]
  right_inv u := by
    apply Subtype.ext
    have h := additive_map_of_image_apply modulus divisor u.val u.property 1
    simpa using h

/-- The source's exact gcd count of additive maps. -/
theorem additive_map_count (modulus divisor : ℕ) [NeZero divisor] :
    Nat.card (ZMod modulus →+ ZMod divisor) = Nat.gcd modulus divisor := by
  rw [Nat.card_congr (additiveMapImageEquiv modulus divisor)]
  change Nat.card (scalarReading (modulus : ZMod divisor)).ker = Nat.gcd modulus divisor
  rw [scalar_reading_kernel_card]
  simp only [ZMod.val_natCast]
  rw [Nat.gcd_comm divisor (modulus % divisor), ← Nat.gcd_rec divisor modulus, Nat.gcd_comm]

/-- Every additive map has the printed scalar form on canonical representatives. -/
theorem additive_map_canonical_formula (modulus divisor : ℕ) [NeZero modulus]
    (F : ZMod modulus →+ ZMod divisor) (state : ZMod modulus) :
    F state = (state.val : ZMod divisor) * F 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val state]
  simpa only [Int.cast_natCast] using additive_map_formula modulus divisor F state.val

/-- The candidate image descends exactly when d divides q times its representative. -/
theorem additive_image_condition_iff_dvd (modulus divisor : ℕ)
    [NeZero divisor] (u : ZMod divisor) :
    (modulus : ZMod divisor) * u = 0 ↔ divisor ∣ modulus * u.val := by
  have h : ((modulus * u.val : ℕ) : ZMod divisor) =
      (modulus : ZMod divisor) * u := by simp
  rw [← h]
  exact ZMod.natCast_eq_zero_iff _ _

/-- Additive maps commute with every common integer-multiplier update. -/
theorem additive_map_commutes_integer_multiplier (modulus divisor : ℕ)
    (F : ZMod modulus →+ ZMod divisor) (multiplier : ℤ) (state : ZMod modulus) :
    F ((multiplier : ZMod modulus) * state) =
      (multiplier : ZMod divisor) * F state := by
  simpa only [zsmul_eq_mul] using (map_zsmul F multiplier state)

end Continuance.NumberOcean
