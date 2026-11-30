import Continuance.SourcePairFiltering.RootReflectionOrbit
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # GRG T4: connect the enhanced code coordinates to the existing roots

Source: condensed construction v0.15, T4; audit v0.39 §46.3.
`codePairMap` takes unscaled Construction A coordinates z to standard y.
It scales squared length by 1/2; on z/√2 it is an isometry. The last
difference is negated, exactly as in the supplied source.
-/

namespace Continuance.GRG

open scoped BigOperators
open Continuance.SourcePairFiltering

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def binaryComparison (u : Fin 4 → ZMod 2) (i : Fin 4) : ZMod 2 :=
  ∑ j : Fin 4, if j = i then 0 else u j

def binaryCodeword (u : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 :=
  ![u 0, u 1, u 2, u 3,
    binaryComparison u 0, binaryComparison u 1,
    binaryComparison u 2, binaryComparison u 3]

def codewordWeight (u : Fin 4 → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i => binaryCodeword u i ≠ 0)).card

theorem binary_code_weight_enumerator :
    (Finset.univ.filter (fun u : Fin 4 → ZMod 2 => codewordWeight u = 0)).card = 1 ∧
    (Finset.univ.filter (fun u : Fin 4 → ZMod 2 => codewordWeight u = 4)).card = 14 ∧
    (Finset.univ.filter (fun u : Fin 4 → ZMod 2 => codewordWeight u = 8)).card = 1 := by
  decide

def codePairMap (z : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![(z 0 + z 4) / 2, (z 0 - z 4) / 2,
    (z 1 + z 5) / 2, (z 1 - z 5) / 2,
    (z 2 + z 6) / 2, (z 2 - z 6) / 2,
    (z 3 + z 7) / 2, (z 7 - z 3) / 2]

def codePairInverse (y : Fin 8 → ℚ) : Fin 8 → ℚ :=
  ![y 0 + y 1, y 2 + y 3, y 4 + y 5, y 6 - y 7,
    y 0 - y 1, y 2 - y 3, y 4 - y 5, y 6 + y 7]

def codePairEquiv : (Fin 8 → ℚ) ≃ (Fin 8 → ℚ) where
  toFun := codePairMap
  invFun := codePairInverse
  left_inv := by intro z; ext i; fin_cases i <;> simp [codePairMap, codePairInverse] <;> ring
  right_inv := by intro z; ext i; fin_cases i <;> simp [codePairMap, codePairInverse]

theorem code_pair_inner_product (z w : Fin 8 → ℚ) :
    (∑ i : Fin 8, codePairMap z i * codePairMap w i) =
      (∑ i : Fin 8, z i * w i) / 2 := by
  simp [codePairMap, Fin.sum_univ_succ]
  ring

/-- The selected comparison code, written as four integer parity equations. -/
def IsCodeLattice (z : Fin 8 → ℤ) : Prop :=
  (z 4 - z 1 - z 2 - z 3) % 2 = 0 ∧
  (z 5 - z 0 - z 2 - z 3) % 2 = 0 ∧
  (z 6 - z 0 - z 1 - z 3) % 2 = 0 ∧
  (z 7 - z 0 - z 1 - z 2) % 2 = 0

theorem code_parity_equation (a b c d : ℤ) :
    (a - b - c - d) % 2 = 0 ↔
      (a : ZMod 2) = (b : ZMod 2) + (c : ZMod 2) + (d : ZMod 2) := by
  have hcast : (a : ZMod 2) = ((b + c + d : ℤ) : ZMod 2) ↔
      a % 2 = (b + c + d) % 2 := ZMod.intCast_eq_intCast_iff' a (b + c + d) 2
  simp only [Int.cast_add] at hcast
  rw [hcast]
  omega

theorem code_lattice_iff_binary_code (z : Fin 8 → ℤ) :
    IsCodeLattice z ↔
      binaryCodeword (fun j => (z (j.castAdd 4) : ZMod 2)) =
        fun k => (z k : ZMod 2) := by
  simp only [IsCodeLattice, code_parity_equation]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    funext k
    fin_cases k <;> simp [binaryCodeword, binaryComparison, Fin.sum_univ_succ]
    all_goals first
      | simpa [add_assoc] using h0.symm
      | simpa [add_assoc] using h1.symm
      | simpa [add_assoc] using h2.symm
      | simpa [add_assoc] using h3.symm
  · intro h
    have h0 := congrFun h (4 : Fin 8)
    have h1 := congrFun h (5 : Fin 8)
    have h2 := congrFun h (6 : Fin 8)
    have h3 := congrFun h (7 : Fin 8)
    simp [binaryCodeword, binaryComparison, Fin.sum_univ_succ] at h0 h1 h2 h3
    exact ⟨by simpa [add_assoc] using h0.symm,
      by simpa [add_assoc] using h1.symm,
      by simpa [add_assoc] using h2.symm,
      by simpa [add_assoc] using h3.symm⟩

/-- Twice the integer-or-half-integer even-sum E₈ coordinates. -/
def IsDoubledE8 (y : Fin 8 → ℤ) : Prop :=
  ((∀ k, y k % 2 = 0) ∨ (∀ k, y k % 2 = 1)) ∧
    (∑ k, y k) % 4 = 0

def doubledCodeMap (z : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![z 0 + z 4, z 0 - z 4, z 1 + z 5, z 1 - z 5,
    z 2 + z 6, z 2 - z 6, z 3 + z 7, z 7 - z 3]

def doubledCodeInverse (y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![(y 0 + y 1) / 2, (y 2 + y 3) / 2,
    (y 4 + y 5) / 2, (y 6 - y 7) / 2,
    (y 0 - y 1) / 2, (y 2 - y 3) / 2,
    (y 4 - y 5) / 2, (y 6 + y 7) / 2]

theorem code_map_in_doubled_e8 (z : Fin 8 → ℤ) (hz : IsCodeLattice z) :
    IsDoubledE8 (doubledCodeMap z) := by
  rcases hz with ⟨h0, h1, h2, h3⟩
  have parity : (z 0 + z 4) % 2 = 0 ∨ (z 0 + z 4) % 2 = 1 := by omega
  constructor
  · rcases parity with heven | hodd
    · left; intro k; fin_cases k <;> simp [doubledCodeMap] <;> omega
    · right; intro k; fin_cases k <;> simp [doubledCodeMap] <;> omega
  · simp [doubledCodeMap, Fin.sum_univ_succ]
    omega

theorem doubled_e8_inverse_in_code (y : Fin 8 → ℤ) (hy : IsDoubledE8 y) :
    IsCodeLattice (doubledCodeInverse y) := by
  rcases hy with ⟨hparity, hsum⟩
  simp [Fin.sum_univ_succ] at hsum
  rcases hparity with heven | hodd
  all_goals
    have h0 := ‹∀ k, y k % 2 = _› (0 : Fin 8)
    have h1 := ‹∀ k, y k % 2 = _› (1 : Fin 8)
    have h2 := ‹∀ k, y k % 2 = _› (2 : Fin 8)
    have h3 := ‹∀ k, y k % 2 = _› (3 : Fin 8)
    have h4 := ‹∀ k, y k % 2 = _› (4 : Fin 8)
    have h5 := ‹∀ k, y k % 2 = _› (5 : Fin 8)
    have h6 := ‹∀ k, y k % 2 = _› (6 : Fin 8)
    have h7 := ‹∀ k, y k % 2 = _› (7 : Fin 8)
    dsimp [IsCodeLattice, doubledCodeInverse]
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega

theorem doubled_code_left_inverse (z : Fin 8 → ℤ) :
    doubledCodeInverse (doubledCodeMap z) = z := by
  ext k
  fin_cases k <;> simp [doubledCodeInverse, doubledCodeMap] <;> omega

theorem doubled_code_right_inverse (y : Fin 8 → ℤ) (hy : IsDoubledE8 y) :
    doubledCodeMap (doubledCodeInverse y) = y := by
  rcases hy.1 with heven | hodd
  all_goals
    have h0 := ‹∀ k, y k % 2 = _› (0 : Fin 8)
    have h1 := ‹∀ k, y k % 2 = _› (1 : Fin 8)
    have h2 := ‹∀ k, y k % 2 = _› (2 : Fin 8)
    have h3 := ‹∀ k, y k % 2 = _› (3 : Fin 8)
    have h4 := ‹∀ k, y k % 2 = _› (4 : Fin 8)
    have h5 := ‹∀ k, y k % 2 = _› (5 : Fin 8)
    have h6 := ‹∀ k, y k % 2 = _› (6 : Fin 8)
    have h7 := ‹∀ k, y k % 2 = _› (7 : Fin 8)
    ext k
    fin_cases k <;> simp [doubledCodeMap, doubledCodeInverse] <;> omega

/-- The complete unbounded lattices agree; this is not a finite-box test. -/
def codeLatticeEquiv : {z : Fin 8 → ℤ // IsCodeLattice z} ≃
    {y : Fin 8 → ℤ // IsDoubledE8 y} where
  toFun z := ⟨doubledCodeMap z, code_map_in_doubled_e8 z z.property⟩
  invFun y := ⟨doubledCodeInverse y, doubled_e8_inverse_in_code y y.property⟩
  left_inv := by intro z; apply Subtype.ext; exact doubled_code_left_inverse z
  right_inv := by intro y; apply Subtype.ext; exact doubled_code_right_inverse y y.property

/-- Unscaled integer code coordinates recovered from an existing doubled root. -/
def rootCodeCoordinates (i : Fin 240) : Fin 8 → ℤ :=
  ![(rootCoord i 0 + rootCoord i 1) / 2,
    (rootCoord i 2 + rootCoord i 3) / 2,
    (rootCoord i 4 + rootCoord i 5) / 2,
    (rootCoord i 6 - rootCoord i 7) / 2,
    (rootCoord i 0 - rootCoord i 1) / 2,
    (rootCoord i 2 - rootCoord i 3) / 2,
    (rootCoord i 4 - rootCoord i 5) / 2,
    (rootCoord i 6 + rootCoord i 7) / 2]

theorem existing_roots_have_code_parity :
    ∀ i : Fin 240,
      binaryCodeword (fun j => (rootCodeCoordinates i (j.castAdd 4) : ZMod 2)) =
        fun k => (rootCodeCoordinates i k : ZMod 2) := by
  decide

theorem existing_roots_have_code_norm :
    ∀ i : Fin 240, (∑ k : Fin 8, rootCodeCoordinates i k ^ 2) = 4 := by
  decide

/-- Exact doubled-coordinate round trip, including the final sign choice. -/
theorem existing_roots_code_round_trip :
    ∀ i : Fin 240,
      let z := rootCodeCoordinates i
      ![z 0 + z 4, z 0 - z 4, z 1 + z 5, z 1 - z 5,
        z 2 + z 6, z 2 - z 6, z 3 + z 7, z 7 - z 3] = rootCoord i := by
  decide

theorem existing_root_split :
    (Finset.univ.filter (fun i : Fin 240 => ∀ k : Fin 8, rootCoord i k % 2 = 0)).card = 112 ∧
    (Finset.univ.filter (fun i : Fin 240 => ∀ k : Fin 8, rootCoord i k % 2 = 1)).card = 128 := by
  decide

/-- The rational Euclidean dot product in either coordinate presentation. -/
def rationalDot (v w : Fin 8 → ℚ) : ℚ := ∑ i, v i * w i

theorem rational_dot_self_ne_zero (normal : Fin 8 → ℚ) (hn : normal ≠ 0) :
    rationalDot normal normal ≠ 0 := by
  intro h
  apply hn
  funext i
  exact ((Finset.sum_mul_self_eq_zero_iff Finset.univ normal).mp h) i (Finset.mem_univ i)

/-- Reflection in the hyperplane perpendicular to the chosen normal. -/
def rationalReflection (normal vector : Fin 8 → ℚ) : Fin 8 → ℚ :=
  fun i => vector i - (2 * rationalDot vector normal / rationalDot normal normal) * normal i

theorem code_pair_sub_scaled (vector normal : Fin 8 → ℚ) (c : ℚ) :
    codePairMap (fun i => vector i - c * normal i) =
      fun i => codePairMap vector i - c * codePairMap normal i := by
  funext i
  fin_cases i <;> simp [codePairMap] <;> ring

/-- The common metric scale cancels from the reflection coefficient. -/
theorem code_pair_reflection_coefficient (normal vector : Fin 8 → ℚ) (hn : normal ≠ 0) :
    2 * rationalDot (codePairMap vector) (codePairMap normal) /
        rationalDot (codePairMap normal) (codePairMap normal) =
      2 * rationalDot vector normal / rationalDot normal normal := by
  have hnorm := rational_dot_self_ne_zero normal hn
  unfold rationalDot
  rw [code_pair_inner_product, code_pair_inner_product]
  change 2 * (rationalDot vector normal / 2) / (rationalDot normal normal / 2) =
    2 * rationalDot vector normal / rationalDot normal normal
  field_simp
  <;> ring

/-- T4's two coordinate constructions carry exactly the same reflection. -/
theorem code_pair_reflection_intertwines (normal vector : Fin 8 → ℚ) (hn : normal ≠ 0) :
    codePairMap (rationalReflection normal vector) =
      rationalReflection (codePairMap normal) (codePairMap vector) := by
  unfold rationalReflection
  rw [code_pair_sub_scaled, code_pair_reflection_coefficient normal vector hn]

end Continuance.GRG
