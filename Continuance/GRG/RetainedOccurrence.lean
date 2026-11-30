import Continuance.NumberOcean.FutureState
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # GRG T5: returned endpoints retain positive occurrence

Source: condensed construction v0.15, T5; atlas T5a–c.
The path executor is the existing NumberOcean.run. A parity fibre below
formalizes the binary-word counting step separately from physical time.
-/

namespace Continuance.GRG

open scoped BigOperators
open Continuance.NumberOcean

variable {State Action : Type*}

def retainedContinuation (update : Action → State → State)
    (actions : List Action) (state : State × ℕ) : State × ℕ :=
  (run update actions state.1, state.2 + actions.length)

theorem retained_endpoint (update : Action → State → State)
    (actions : List Action) (state : State × ℕ) :
    (retainedContinuation update actions state).1 = run update actions state.1 := rfl

theorem retained_grade (update : Action → State → State)
    (actions : List Action) (state : State × ℕ) :
    (retainedContinuation update actions state).2 = state.2 + actions.length := rfl

theorem nonempty_return_changes_retained_state (update : Action → State → State)
    (actions : List Action) (state : State × ℕ) (hne : actions ≠ [])
    (hreturn : run update actions state.1 = state.1) :
    (retainedContinuation update actions state).1 = state.1 ∧
      retainedContinuation update actions state ≠ state := by
  refine ⟨hreturn, ?_⟩
  intro heq
  have hgrade := congrArg Prod.snd heq
  have hlen : actions.length ≠ 0 := by simpa using hne
  change state.2 + actions.length = state.2 at hgrade
  omega

def quarterTurn (state : ℤ × ℤ) : ℤ × ℤ := (-state.2, state.1)

theorem four_quarter_turns_return (state : ℤ × ℤ) :
    quarterTurn (quarterTurn (quarterTurn (quarterTurn state))) = state := by
  simp [quarterTurn]

theorem four_turns_retain_four (state : ℤ × ℤ) :
    retainedContinuation (fun _ : Unit => quarterTurn) [(), (), (), ()] (state, 0) =
      (state, 4) := by
  simp [retainedContinuation, run, quarterTurn]

/-- A parity-constrained (n+1)-bit word is freely specified by n bits.
The first bit is uniquely determined by the target parity and the tail. -/
def parityFibreEquiv (n : ℕ) (target : ZMod 2) :
    {word : Fin (n + 1) → ZMod 2 // ∑ i, word i = target} ≃ (Fin n → ZMod 2) where
  toFun word := fun i => word.val i.succ
  invFun tail := ⟨Fin.cons (target - ∑ i, tail i) tail, by simp [Fin.sum_univ_succ]⟩
  left_inv := by
    intro word
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    have h := word.property
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero]
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using h.symm)
  right_inv := by intro tail; rfl

theorem parity_fibre_card (n : ℕ) (target : ZMod 2) :
    Fintype.card {word : Fin (n + 1) → ZMod 2 // ∑ i, word i = target} = 2 ^ n := by
  rw [Fintype.card_congr (parityFibreEquiv n target)]
  simp

/-- Any fixed-length binary encoding must have enough distinct codewords. -/
theorem fixed_length_encoding_bound {Classes : Type*} [Fintype Classes]
    (bits : ℕ) (encode : Classes → (Fin bits → ZMod 2))
    (hinjective : Function.Injective encode) :
    Fintype.card Classes ≤ 2 ^ bits := by
  simpa using Fintype.card_le_of_injective encode hinjective

/-- The parity-fibre representation attains the bound with exactly n bits. -/
theorem parity_fibre_encoding_optimal (n bits : ℕ) (target : ZMod 2)
    (encode : {word : Fin (n + 1) → ZMod 2 // ∑ i, word i = target} →
      (Fin bits → ZMod 2)) (hinjective : Function.Injective encode) :
    n ≤ bits := by
  have h := fixed_length_encoding_bound bits encode hinjective
  rw [parity_fibre_card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- A binary choice records whether the reference direction is reversed. -/
def turnSign (bit : ZMod 2) (state : ℤ × ℤ) : ℤ × ℤ :=
  if bit = 0 then state else (-state.1, -state.2)

theorem turn_bit_cases (bit : ZMod 2) : bit = 0 ∨ bit = 1 :=
  (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) bit

theorem turn_sign_add (a b : ZMod 2) (state : ℤ × ℤ) :
    turnSign a (turnSign b state) = turnSign (a + b) state := by
  rcases turn_bit_cases a with rfl | rfl <;>
    rcases turn_bit_cases b with rfl | rfl <;>
      simp [turnSign, show (1 + 1 : ZMod 2) = 0 by decide]

/-- Zero chooses J; one chooses its actual inverse. -/
def signedQuarterTurn (bit : ZMod 2) (state : ℤ × ℤ) : ℤ × ℤ :=
  if bit = 0 then quarterTurn state else (state.2, -state.1)

theorem inverse_quarter_turn (state : ℤ × ℤ) :
    signedQuarterTurn 1 (quarterTurn state) = state ∧
      quarterTurn (signedQuarterTurn 1 state) = state := by
  simp [signedQuarterTurn, quarterTurn]

theorem quarter_turn_sign (bit : ZMod 2) (state : ℤ × ℤ) :
    quarterTurn (turnSign bit state) = turnSign bit (quarterTurn state) := by
  rcases turn_bit_cases bit with rfl | rfl <;> simp [turnSign, quarterTurn]

theorem signed_quarter_turn_eq (bit : ZMod 2) (state : ℤ × ℤ) :
    signedQuarterTurn bit state = quarterTurn (turnSign bit state) := by
  rcases turn_bit_cases bit with rfl | rfl <;> simp [turnSign, signedQuarterTurn, quarterTurn]

theorem quarter_turn_iterate_sign (n : ℕ) (bit : ZMod 2) (state : ℤ × ℤ) :
    quarterTurn^[n] (turnSign bit state) = turnSign bit (quarterTurn^[n] state) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, quarter_turn_sign,
      Function.iterate_succ_apply']

/-- The existing left-to-right executor reads exactly the word's sign parity. -/
theorem signed_turn_list_formula (word : List (ZMod 2)) (state : ℤ × ℤ) :
    run signedQuarterTurn word state =
      turnSign word.sum (quarterTurn^[word.length] state) := by
  induction word generalizing state with
  | nil => simp [run, turnSign]
  | cons bit rest ih =>
      rw [run, ih, signed_quarter_turn_eq, quarter_turn_sign,
        quarter_turn_iterate_sign, turn_sign_add]
      simp only [List.sum_cons, List.length_cons]
      rw [Function.iterate_succ_apply]
      rw [add_comm rest.sum bit]

theorem signed_turn_word_formula (n : ℕ) (word : Fin n → ZMod 2) (state : ℤ × ℤ) :
    run signedQuarterTurn (List.ofFn word) state =
      turnSign (∑ i, word i) (quarterTurn^[n] state) := by
  simpa [Fin.sum_ofFn] using signed_turn_list_formula (List.ofFn word) state

theorem quarter_turn_iterate_nonzero (n : ℕ) (state : ℤ × ℤ) (hs : state ≠ (0, 0)) :
    quarterTurn^[n] state ≠ (0, 0) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa [quarterTurn, Prod.ext_iff, and_comm] using ih

theorem turn_sign_injective (state : ℤ × ℤ) (hs : state ≠ (0, 0)) :
    Function.Injective (fun bit => turnSign bit state) := by
  have hdistinct : state ≠ (-state.1, -state.2) := by
    intro h
    apply hs
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega
  intro a b h
  rcases turn_bit_cases a with rfl | rfl <;>
    rcases turn_bit_cases b with rfl | rfl <;> simp_all [turnSign, Ne.symm hdistinct]

/-- For a nonzero starting direction, endpoint agreement is precisely parity. -/
theorem signed_turn_endpoint_iff_parity (n : ℕ) (word : Fin n → ZMod 2)
    (state : ℤ × ℤ) (hs : state ≠ (0, 0)) (target : ZMod 2) :
    run signedQuarterTurn (List.ofFn word) state =
        turnSign target (quarterTurn^[n] state) ↔ (∑ i, word i) = target := by
  rw [signed_turn_word_formula]
  exact (turn_sign_injective _ (quarter_turn_iterate_nonzero n state hs)).eq_iff

/-- A fixed endpoint after n+1 actual signed turns leaves exactly n free bits. -/
def signedTurnFibreEquiv (n : ℕ) (state : ℤ × ℤ) (hs : state ≠ (0, 0))
    (target : ZMod 2) :
    {word : Fin (n + 1) → ZMod 2 //
      run signedQuarterTurn (List.ofFn word) state =
        turnSign target (quarterTurn^[n + 1] state)} ≃ (Fin n → ZMod 2) :=
  (Equiv.subtypeEquivRight (fun word =>
    signed_turn_endpoint_iff_parity (n + 1) word state hs target)).trans
      (parityFibreEquiv n target)

theorem signed_turn_endpoint_fibre_card (n : ℕ) (state : ℤ × ℤ)
    (hs : state ≠ (0, 0)) (target : ZMod 2) :
    Fintype.card {word : Fin (n + 1) → ZMod 2 //
      run signedQuarterTurn (List.ofFn word) state =
        turnSign target (quarterTurn^[n + 1] state)} = 2 ^ n := by
  rw [Fintype.card_congr (signedTurnFibreEquiv n state hs target)]
  simp

/-- Apply the same signed turns to every coordinate pair. Taking Index=Fin 4
gives the eight-dimensional root action, with doubled integer coordinates. -/
theorem signed_turn_vector_endpoint_iff_parity {Index : Type*} (n : ℕ)
    (word : Fin n → ZMod 2) (state : Index → ℤ × ℤ)
    (hs : state ≠ fun _ => (0, 0)) (target : ZMod 2) :
    (fun i => run signedQuarterTurn (List.ofFn word) (state i)) =
        (fun i => turnSign target (quarterTurn^[n] (state i))) ↔
      (∑ i, word i) = target := by
  constructor
  · intro h
    have hwitness : ∃ i, state i ≠ (0, 0) := by
      by_contra hnone
      apply hs
      funext i
      by_contra hi
      exact hnone ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hwitness
    exact (signed_turn_endpoint_iff_parity n word (state i) hi target).mp (congrFun h i)
  · intro h
    funext i
    rw [signed_turn_word_formula, h]

def signedTurnVectorFibreEquiv {Index : Type*} (n : ℕ)
    (state : Index → ℤ × ℤ) (hs : state ≠ fun _ => (0, 0)) (target : ZMod 2) :
    {word : Fin (n + 1) → ZMod 2 //
      (fun i => run signedQuarterTurn (List.ofFn word) (state i)) =
        (fun i => turnSign target (quarterTurn^[n + 1] (state i)))} ≃ (Fin n → ZMod 2) :=
  (Equiv.subtypeEquivRight (fun word =>
    signed_turn_vector_endpoint_iff_parity (n + 1) word state hs target)).trans
      (parityFibreEquiv n target)

theorem signed_turn_vector_fibre_card {Index : Type*} [Fintype Index] (n : ℕ)
    (state : Index → ℤ × ℤ) (hs : state ≠ fun _ => (0, 0)) (target : ZMod 2) :
    Fintype.card {word : Fin (n + 1) → ZMod 2 //
      (fun i => run signedQuarterTurn (List.ofFn word) (state i)) =
        (fun i => turnSign target (quarterTurn^[n + 1] (state i)))} = 2 ^ n := by
  rw [Fintype.card_congr (signedTurnVectorFibreEquiv n state hs target)]
  simp

theorem signed_turn_vector_encoding_optimal {Index : Type*} [Fintype Index] (n bits : ℕ)
    (state : Index → ℤ × ℤ) (hs : state ≠ fun _ => (0, 0)) (target : ZMod 2)
    (encode : {word : Fin (n + 1) → ZMod 2 //
      (fun i => run signedQuarterTurn (List.ofFn word) (state i)) =
        (fun i => turnSign target (quarterTurn^[n + 1] (state i)))} → (Fin bits → ZMod 2))
    (hinjective : Function.Injective encode) : n ≤ bits := by
  have h := fixed_length_encoding_bound bits encode hinjective
  rw [signed_turn_vector_fibre_card n state hs target] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end Continuance.GRG
