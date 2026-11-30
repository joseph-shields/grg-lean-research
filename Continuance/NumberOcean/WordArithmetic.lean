import Continuance.NumberOcean.WordRecovery
import Mathlib.Tactic

/-!
# Arithmetic of words and retained remainders

Source: PUB01, unnumbered paragraphs and equations `eq:words`, `eq:addcarry`,
and `eq:mirrorword` in `sources/PUB01/source/paper.tex`, lines 91–114.
-/

namespace Continuance.NumberOcean

/-- The printed modulo-21 paths reach the same final state. -/
theorem mod21_carry_paths :
    successor 21 10 13 = 4 ∧
    successor 21 2 4 = 8 ∧
    successor 21 2 13 = 5 ∧
    successor 21 10 5 = 8 := by
  decide

/-- Both printed weighted-quotient calculations equal 12. -/
theorem mod21_carry_quotients :
    2 * emittedQuotient 21 10 13 +
      emittedQuotient 21 2 (successor 21 10 13) = 12 ∧
    10 * emittedQuotient 21 2 13 +
      emittedQuotient 21 10 (successor 21 2 13) = 12 := by
  decide

/-- The four individual quotients used in the printed modulo-21 equality. -/
theorem mod21_carry_quotient_values :
    emittedQuotient 21 10 13 = 6 ∧
    emittedQuotient 21 2 4 = 0 ∧
    emittedQuotient 21 2 13 = 1 ∧
    emittedQuotient 21 10 5 = 2 := by
  decide

/-- Concatenating two words retains the positional weight of the first. -/
theorem word_concatenation (modulus base firstWidth secondWidth : ℕ)
    (state : Fin modulus) :
    wordValue modulus base (firstWidth + secondWidth) state =
      base ^ secondWidth * wordValue modulus base firstWidth state +
      wordValue modulus base secondWidth
        (wordSuccessor modulus base firstWidth state) := by
  have hpositive : 0 < modulus := lt_of_le_of_lt (Nat.zero_le _) state.isLt
  simpa [wordValue, wordSuccessor, pow_add, Nat.mul_comm,
    Nat.mul_left_comm, Nat.mul_assoc] using
    emitted_quotient_composition modulus (base ^ secondWidth)
      (base ^ firstWidth) state.val hpositive

/-- The retained state after adding two inputs is the sum of the retained
states modulo the same modulus. -/
theorem successor_addition (modulus multiplier first second : ℕ) :
    successor modulus multiplier ((first + second) % modulus) =
      (successor modulus multiplier first +
        successor modulus multiplier second) % modulus := by
  unfold successor
  calc
    (multiplier * ((first + second) % modulus)) % modulus =
        (multiplier * (first + second)) % modulus := by
          simp only [Nat.mul_mod, Nat.mod_mod]
    _ = (multiplier * first + multiplier * second) % modulus := by
          rw [Nat.mul_add]
    _ = ((multiplier * first) % modulus +
        (multiplier * second) % modulus) % modulus := by
          rw [Nat.add_mod]

/-- The source's addition-wrap formula, written without truncated subtraction:
`W(v) + B h = W(r) + W(s) + c`. -/
theorem word_addition_wrap (modulus multiplier first second : ℕ)
    (hmodulus : 0 < modulus) :
    emittedQuotient modulus multiplier ((first + second) % modulus) +
      multiplier * ((first + second) / modulus) =
    emittedQuotient modulus multiplier first +
      emittedQuotient modulus multiplier second +
      (successor modulus multiplier first +
        successor modulus multiplier second) / modulus := by
  let remFirst := successor modulus multiplier first
  let remSecond := successor modulus multiplier second
  let remSum := successor modulus multiplier ((first + second) % modulus)
  let v := (first + second) % modulus
  let h := (first + second) / modulus
  let c := (remFirst + remSecond) / modulus
  let wFirst := emittedQuotient modulus multiplier first
  let wSecond := emittedQuotient modulus multiplier second
  let wV := emittedQuotient modulus multiplier v
  have hfirst : modulus * wFirst + remFirst = multiplier * first :=
    quotient_remainder_balance _ _ _
  have hsecond : modulus * wSecond + remSecond = multiplier * second :=
    quotient_remainder_balance _ _ _
  have hv : modulus * h + v = first + second := Nat.div_add_mod _ _
  have hword : modulus * wV + remSum = multiplier * v :=
    quotient_remainder_balance _ _ _
  have hcarry : modulus * c + (remFirst + remSecond) % modulus =
      remFirst + remSecond := Nat.div_add_mod _ _
  have hremain : remSum = (remFirst + remSecond) % modulus :=
    successor_addition modulus multiplier first second
  have hscaled := congrArg (fun n => multiplier * n) hv
  change wV + multiplier * h = wFirst + wSecond + c
  nlinarith

/-- The source's width-`k` addition equation on canonical states, rearranged
to keep all terms in natural numbers. -/
theorem word_addition_source (modulus base width : ℕ)
    (first second : Fin modulus) :
    wordValue modulus base width
        ⟨(first.val + second.val) % modulus,
          Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) first.isLt)⟩ +
      base ^ width * ((first.val + second.val) / modulus) =
    wordValue modulus base width first + wordValue modulus base width second +
      ((wordSuccessor modulus base width first).val +
        (wordSuccessor modulus base width second).val) / modulus := by
  exact word_addition_wrap modulus (base ^ width) first.val second.val
    (lt_of_le_of_lt (Nat.zero_le _) first.isLt)

/-- The same addition operation retains the sum of successor states modulo q. -/
theorem word_addition_successor (modulus base width : ℕ)
    (first second : Fin modulus) :
    (wordSuccessor modulus base width
        ⟨(first.val + second.val) % modulus,
          Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) first.isLt)⟩).val =
      ((wordSuccessor modulus base width first).val +
        (wordSuccessor modulus base width second).val) % modulus := by
  exact successor_addition modulus (base ^ width) first.val second.val

/-- A reflected nonzero state has complementary words, with one boundary-hit
correction exactly when the first product is divisible by the modulus. -/
theorem reflected_word_boundary (modulus multiplier state : ℕ)
    (hmodulus : 0 < modulus) (hmultiplier : 0 < multiplier)
    (hstate_lt : state < modulus) :
    emittedQuotient modulus multiplier state +
      emittedQuotient modulus multiplier (modulus - state) =
    multiplier - 1 + if modulus ∣ multiplier * state then 1 else 0 := by
  let remFirst := successor modulus multiplier state
  let remSecond := successor modulus multiplier (modulus - state)
  let carry := (remFirst + remSecond) / modulus
  have hsumstate : state + (modulus - state) = modulus := by omega
  have hself : modulus / modulus = 1 := Nat.div_self hmodulus
  have hwrap := word_addition_wrap modulus multiplier state (modulus - state) hmodulus
  have hbalance : multiplier = emittedQuotient modulus multiplier state +
      emittedQuotient modulus multiplier (modulus - state) + carry := by
    simpa [carry, remFirst, remSecond, hsumstate, hself, emittedQuotient] using hwrap
  have hmodsum : (remFirst + remSecond) % modulus = 0 := by
    have h := successor_addition modulus multiplier state (modulus - state)
    simpa [hsumstate, successor, remFirst, remSecond] using h.symm
  have hcarry : modulus * carry = remFirst + remSecond := by
    have h := Nat.div_add_mod (remFirst + remSecond) modulus
    simpa [carry, hmodsum] using h
  have hfirst_lt : remFirst < modulus := successor_is_valid _ _ _ hmodulus
  have hsecond_lt : remSecond < modulus := successor_is_valid _ _ _ hmodulus
  by_cases hdiv : modulus ∣ multiplier * state
  · have hzero : remFirst = 0 := by
      exact Nat.mod_eq_zero_of_dvd hdiv
    have hcarryzero : carry = 0 := by
      nlinarith
    simp [hdiv]
    omega
  · have hnonzero : 0 < remFirst := by
      have hne : remFirst ≠ 0 := by
        intro hzero
        exact hdiv (Nat.dvd_of_mod_eq_zero hzero)
      omega
    have hcarryone : carry = 1 := by
      nlinarith
    simp [hdiv]
    omega

/-- The printed width-`k` reflection equation on a genuine nonzero state. -/
theorem reflected_word_source (modulus base width : ℕ)
    (state : Fin modulus) (hstate : 0 < state.val) (hbase : 0 < base) :
    wordValue modulus base width state +
      wordValue modulus base width
        ⟨modulus - state.val, by omega⟩ =
    base ^ width - 1 +
      if modulus ∣ base ^ width * state.val then 1 else 0 := by
  exact reflected_word_boundary modulus (base ^ width) state.val
    (lt_of_le_of_lt (Nat.zero_le _) state.isLt) (pow_pos hbase _)
    state.isLt

/-- A base coprime to the modulus cannot hit the reflection boundary on a
nonzero canonical state. -/
theorem unit_base_no_reflection_boundary (modulus base width : ℕ)
    (state : Fin modulus) (hstate : 0 < state.val)
    (hcoprime : Nat.Coprime base modulus) :
    ¬modulus ∣ base ^ width * state.val := by
  intro hdiv
  have hcop : Nat.Coprime modulus (base ^ width) :=
    (hcoprime.pow_left width).symm
  have hstate_dvd : modulus ∣ state.val := hcop.dvd_mul_left.mp hdiv
  have hzero := Nat.mod_eq_zero_of_dvd hstate_dvd
  have hcanonical := Nat.mod_eq_of_lt state.isLt
  omega

/-- For a unit base, the two complete width-`k` word values sum to the
all-maximal width-`k` word. -/
theorem reflected_word_unit_base (modulus base width : ℕ)
    (state : Fin modulus) (hstate : 0 < state.val) (hbase : 0 < base)
    (hcoprime : Nat.Coprime base modulus) :
    wordValue modulus base width state +
      wordValue modulus base width
        ⟨modulus - state.val, by omega⟩ = base ^ width - 1 := by
  rw [reflected_word_source modulus base width state hstate hbase]
  simp [unit_base_no_reflection_boundary modulus base width state hstate hcoprime]

/-- At every digit position, complementary initial states emit digits whose
sum is one less than the base. This is the digitwise form of the source claim. -/
theorem reflected_digits_unit_base (modulus base position : ℕ)
    (state : Fin modulus) (hstate : 0 < state.val) (hbase : 0 < base)
    (hcoprime : Nat.Coprime base modulus) :
    wordValue modulus base 1 (wordSuccessor modulus base position state) +
      wordValue modulus base 1
        (wordSuccessor modulus base position
          ⟨modulus - state.val, by omega⟩) = base - 1 := by
  let mirror : Fin modulus := ⟨modulus - state.val, by omega⟩
  have hprefix := reflected_word_unit_base modulus base position state
    hstate hbase hcoprime
  have hlong := reflected_word_unit_base modulus base (position + 1) state
    hstate hbase hcoprime
  have hfirst := word_concatenation modulus base position 1 state
  have hsecond := word_concatenation modulus base position 1 mirror
  change wordValue modulus base 1 (wordSuccessor modulus base position state) +
    wordValue modulus base 1 (wordSuccessor modulus base position mirror) = base - 1
  simp only [pow_one] at hfirst hsecond
  simp only [pow_succ] at hlong
  change wordValue modulus base position state +
    wordValue modulus base position mirror = base ^ position - 1 at hprefix
  change wordValue modulus base (position + 1) state +
    wordValue modulus base (position + 1) mirror =
      base ^ position * base - 1 at hlong
  have hpow : 0 < base ^ position := pow_pos hbase _
  have hpowlong : 0 < base ^ position * base := Nat.mul_pos hpow hbase
  have hp : wordValue modulus base position state +
      wordValue modulus base position mirror + 1 = base ^ position := by omega
  have hl : wordValue modulus base (position + 1) state +
      wordValue modulus base (position + 1) mirror + 1 =
        base ^ position * base := by omega
  have hbasepred : base - 1 + 1 = base := by omega
  nlinarith

end Continuance.NumberOcean
