import Continuance.GRG.RootCarrier
import Continuance.NumberOcean.FutureState
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # T4: both complete shortest-vector descriptions and the eight-generator orbit

Coordinates are doubled on the standard E₈ side and unscaled integers on the
Construction A side. Norms eight and four both represent physical norm squared
two. Lookup arrays below are witnesses; their coordinate identities are checked
by the kernel, and the exhaustion/minimum arguments are universal proofs.
-/

namespace Continuance.GRG

open scoped BigOperators
open Continuance.SourcePairFiltering

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def integerSquaredNorm (v : Fin 8 → ℤ) : ℤ := ∑ k, v k ^ 2

theorem integer_coordinate_square_le (v : Fin 8 → ℤ) (k : Fin 8) :
    v k ^ 2 ≤ integerSquaredNorm v :=
  Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ k)

theorem even_coordinate_options (v : Fin 8 → ℤ) (hbound : integerSquaredNorm v ≤ 8)
    (heven : ∀ k, v k % 2 = 0) (k : Fin 8) :
    v k = -2 ∨ v k = 0 ∨ v k = 2 := by
  have hs := integer_coordinate_square_le v k
  have hp := heven k
  have hlo : -2 ≤ v k := by nlinarith
  have hhi : v k ≤ 2 := by nlinarith
  omega

theorem odd_coordinate_options (v : Fin 8 → ℤ) (hbound : integerSquaredNorm v ≤ 8)
    (hodd : ∀ k, v k % 2 = 1) (k : Fin 8) : v k = -1 ∨ v k = 1 := by
  have hs := integer_coordinate_square_le v k
  have hp := hodd k
  have hlo : -2 ≤ v k := by nlinarith
  have hhi : v k ≤ 2 := by nlinarith
  omega

def nonzeroCoordinates (v : Fin 8 → ℤ) : Finset (Fin 8) :=
  Finset.univ.filter (fun k => v k ≠ 0)

theorem even_norm_from_support (v : Fin 8 → ℤ) (hbound : integerSquaredNorm v ≤ 8)
    (heven : ∀ k, v k % 2 = 0) :
    integerSquaredNorm v = 4 * (nonzeroCoordinates v).card := by
  have hsq : ∀ k, v k ^ 2 = if v k ≠ 0 then (4 : ℤ) else 0 := by
    intro k
    rcases even_coordinate_options v hbound heven k with h | h | h <;> simp [h]
  simp_rw [integerSquaredNorm, hsq]
  rw [← Finset.sum_filter]
  simp [nonzeroCoordinates, mul_comm]

theorem standard_lattice_minimum (v : Fin 8 → ℤ) (hv : IsDoubledE8 v) (hne : v ≠ 0) :
    8 ≤ integerSquaredNorm v := by
  by_contra h
  have hbound : integerSquaredNorm v ≤ 8 := by omega
  rcases hv with ⟨heven | hodd, hsum⟩
  · have hnorm := even_norm_from_support v hbound heven
    have hnonempty : (nonzeroCoordinates v).Nonempty := by
      by_contra hempty
      apply hne
      funext k
      change v k = 0
      by_contra hk
      exact hempty ⟨k, by simp [nonzeroCoordinates, hk]⟩
    have hcardpos := Finset.card_pos.mpr hnonempty
    have hcard : (nonzeroCoordinates v).card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hjnz : v j ≠ 0 := by
      have hjmem : j ∈ nonzeroCoordinates v := by rw [hj]; simp
      simpa [nonzeroCoordinates] using hjmem
    have hother : ∀ k, k ≠ j → v k = 0 := by
      intro k hkj
      by_contra hk
      have hkS : k ∈ nonzeroCoordinates v := by simp [nonzeroCoordinates, hk]
      rw [hj] at hkS
      exact hkj (Finset.mem_singleton.mp hkS)
    have hsumj : (∑ k : Fin 8, v k) = v j := by
      exact Finset.sum_eq_single j (fun k _ hk => hother k hk)
        (fun hjnone => (hjnone (Finset.mem_univ j)).elim)
    rw [hsumj] at hsum
    rcases even_coordinate_options v hbound heven j with h | h | h <;> omega
  · have hsq : ∀ k, v k ^ 2 = 1 := by
      intro k
      rcases odd_coordinate_options v hbound hodd k with h | h <;> simp [h]
    have hnorm : integerSquaredNorm v = 8 := by simp [integerSquaredNorm, hsq]
    omega

def diagonalVector (i j : Fin 8) (s t : Bool) : Fin 8 → ℤ :=
  fun k => if k = i then (if s then 2 else -2)
    else if k = j then (if t then 2 else -2) else 0

def halfVector (signs : Fin 8 → Bool) : Fin 8 → ℤ :=
  fun k => if signs k then 1 else -1

def diagonalIndexData : Array Nat := #[
  0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
  0, 2, 1, 3, 0, 0, 0, 0, 28, 29, 30, 31, 32, 33, 34, 35,
  36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,
  4, 6, 5, 7, 28, 30, 29, 31, 0, 0, 0, 0, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
  8, 10, 9, 11, 32, 34, 33, 35, 52, 54, 53, 55, 0, 0, 0, 0,
  72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
  12, 14, 13, 15, 36, 38, 37, 39, 56, 58, 57, 59, 72, 74, 73, 75,
  0, 0, 0, 0, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
  16, 18, 17, 19, 40, 42, 41, 43, 60, 62, 61, 63, 76, 78, 77, 79,
  88, 90, 89, 91, 0, 0, 0, 0, 100, 101, 102, 103, 104, 105, 106, 107,
  20, 22, 21, 23, 44, 46, 45, 47, 64, 66, 65, 67, 80, 82, 81, 83,
  92, 94, 93, 95, 100, 102, 101, 103, 0, 0, 0, 0, 108, 109, 110, 111,
  24, 26, 25, 27, 48, 50, 49, 51, 68, 70, 69, 71, 84, 86, 85, 87,
  96, 98, 97, 99, 104, 106, 105, 107, 108, 110, 109, 111, 0, 0, 0, 0
]

def halfIndexData : Array Nat := #[
  112, 0, 0, 208, 0, 192, 160, 0, 0, 184, 152, 0, 136, 0, 0, 232,
  0, 180, 148, 0, 132, 0, 0, 228, 124, 0, 0, 220, 0, 204, 172, 0,
  0, 178, 146, 0, 130, 0, 0, 226, 122, 0, 0, 218, 0, 202, 170, 0,
  118, 0, 0, 214, 0, 198, 166, 0, 0, 190, 158, 0, 142, 0, 0, 238,
  0, 177, 145, 0, 129, 0, 0, 225, 121, 0, 0, 217, 0, 201, 169, 0,
  117, 0, 0, 213, 0, 197, 165, 0, 0, 189, 157, 0, 141, 0, 0, 237,
  115, 0, 0, 211, 0, 195, 163, 0, 0, 187, 155, 0, 139, 0, 0, 235,
  0, 183, 151, 0, 135, 0, 0, 231, 127, 0, 0, 223, 0, 207, 175, 0,
  0, 176, 144, 0, 128, 0, 0, 224, 120, 0, 0, 216, 0, 200, 168, 0,
  116, 0, 0, 212, 0, 196, 164, 0, 0, 188, 156, 0, 140, 0, 0, 236,
  114, 0, 0, 210, 0, 194, 162, 0, 0, 186, 154, 0, 138, 0, 0, 234,
  0, 182, 150, 0, 134, 0, 0, 230, 126, 0, 0, 222, 0, 206, 174, 0,
  113, 0, 0, 209, 0, 193, 161, 0, 0, 185, 153, 0, 137, 0, 0, 233,
  0, 181, 149, 0, 133, 0, 0, 229, 125, 0, 0, 221, 0, 205, 173, 0,
  0, 179, 147, 0, 131, 0, 0, 227, 123, 0, 0, 219, 0, 203, 171, 0,
  119, 0, 0, 215, 0, 199, 167, 0, 0, 191, 159, 0, 143, 0, 0, 239
]

def diagonalIndexCode (i j : Fin 8) (s t : Bool) : ℕ :=
  (i.val * 8 + j.val) * 4 + (if s then 2 else 0) + (if t then 1 else 0)

theorem diagonal_index_bound : ∀ i j s t, diagonalIndexData[diagonalIndexCode i j s t]! < 240 := by decide

def diagonalIndex (i j : Fin 8) (s t : Bool) : Fin 240 :=
  ⟨diagonalIndexData[diagonalIndexCode i j s t]!, diagonal_index_bound i j s t⟩

def halfIndexCode (signs : Fin 8 → Bool) : ℕ :=
  ∑ k, if signs k then 2 ^ k.val else 0

theorem half_index_bound : ∀ signs, halfIndexData[halfIndexCode signs]! < 240 := by decide

def halfIndex (signs : Fin 8 → Bool) : Fin 240 :=
  ⟨halfIndexData[halfIndexCode signs]!, half_index_bound signs⟩

theorem diagonal_lookup_checked : ∀ i j s t, i ≠ j →
    rootCoord (diagonalIndex i j s t) = diagonalVector i j s t := by decide

theorem half_lookup_checked : ∀ signs, (∑ k, halfVector signs k) % 4 = 0 →
    rootCoord (halfIndex signs) = halfVector signs := by decide

theorem existing_root_lattice_checked : ∀ i : Fin 240, IsDoubledE8 (rootCoord i) := by
  unfold IsDoubledE8
  decide

theorem existing_root_coordinates_injective : Function.Injective rootCoord := by decide

theorem code_root_split_checked :
    (Finset.univ.filter (fun i : Fin 240 => ∃ k : Fin 8,
      rootCodeCoordinates i k = 2 ∨ rootCodeCoordinates i k = -2)).card = 16 ∧
    (Finset.univ.filter (fun i : Fin 240 => ¬∃ k : Fin 8,
      rootCodeCoordinates i k = 2 ∨ rootCodeCoordinates i k = -2)).card = 224 := by decide


theorem standard_root_exhaustion (v : Fin 8 → ℤ) (hv : IsDoubledE8 v)
    (hnorm : integerSquaredNorm v = 8) : ∃ i : Fin 240, rootCoord i = v := by
  rcases hv with ⟨heven | hodd, hsum⟩
  · have hnormS := even_norm_from_support v hnorm.le heven
    have hcard : (nonzeroCoordinates v).card = 2 := by omega
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hcard
    have hi : v i ≠ 0 := by
      have : i ∈ nonzeroCoordinates v := by rw [hS]; simp
      simpa [nonzeroCoordinates] using this
    have hj : v j ≠ 0 := by
      have : j ∈ nonzeroCoordinates v := by rw [hS]; simp
      simpa [nonzeroCoordinates] using this
    let s : Bool := decide (v i = 2)
    let t : Bool := decide (v j = 2)
    have hvec : diagonalVector i j s t = v := by
      funext k
      by_cases hki : k = i
      · subst k
        rcases even_coordinate_options v hnorm.le heven i with h | h | h <;>
          simp_all [diagonalVector, s]
      · by_cases hkj : k = j
        · subst k
          rcases even_coordinate_options v hnorm.le heven j with h | h | h <;>
            simp_all [diagonalVector, t]
        · have hk : v k = 0 := by
            by_contra h
            have : k ∈ nonzeroCoordinates v := by simp [nonzeroCoordinates, h]
            rw [hS] at this
            simp_all
          simp [diagonalVector, hki, hkj, hk]
    exact ⟨diagonalIndex i j s t, (diagonal_lookup_checked i j s t hij).trans hvec⟩
  · let signs : Fin 8 → Bool := fun k => decide (v k = 1)
    have hvec : halfVector signs = v := by
      funext k
      rcases odd_coordinate_options v hnorm.le hodd k with h | h <;>
        simp [halfVector, signs, h]
    refine ⟨halfIndex signs, ?_⟩
    exact (half_lookup_checked signs (by simpa [hvec] using hsum)).trans hvec

theorem existing_root_is_shortest (i : Fin 240) :
    IsDoubledE8 (rootCoord i) ∧ integerSquaredNorm (rootCoord i) = 8 := by
  constructor
  · exact existing_root_lattice_checked i
  · simpa [integerSquaredNorm, rootDot, pow_two] using root_all_squared_norm_eight i

theorem standard_shortest_vectors_iff (v : Fin 8 → ℤ) :
    (IsDoubledE8 v ∧ integerSquaredNorm v = 8) ↔ ∃ i : Fin 240, rootCoord i = v := by
  constructor
  · rintro ⟨hv, hn⟩; exact standard_root_exhaustion v hv hn
  · rintro ⟨i, rfl⟩; exact existing_root_is_shortest i

theorem doubled_map_squared_norm (v : Fin 8 → ℤ) :
    integerSquaredNorm (doubledCodeMap v) = 2 * integerSquaredNorm v := by
  simp [integerSquaredNorm, doubledCodeMap, Fin.sum_univ_succ]
  ring

theorem code_lattice_minimum (v : Fin 8 → ℤ) (hv : IsCodeLattice v) (hne : v ≠ 0) :
    4 ≤ integerSquaredNorm v := by
  have hmap : doubledCodeMap v ≠ 0 := by
    intro h
    have hinv := doubled_code_left_inverse v
    rw [h] at hinv
    apply hne
    funext k
    have hk := congrFun hinv.symm k
    fin_cases k <;> simpa [doubledCodeInverse] using hk
  have h := standard_lattice_minimum _ (code_map_in_doubled_e8 v hv) hmap
  rw [doubled_map_squared_norm] at h
  omega

theorem code_shortest_vectors_iff (v : Fin 8 → ℤ) :
    (IsCodeLattice v ∧ integerSquaredNorm v = 4) ↔
      ∃ i : Fin 240, rootCodeCoordinates i = v := by
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨i, hi⟩ := standard_root_exhaustion (doubledCodeMap v)
      (code_map_in_doubled_e8 v hv) (by rw [doubled_map_squared_norm, hn]; norm_num)
    refine ⟨i, ?_⟩
    have hround := existing_roots_code_round_trip i
    change doubledCodeMap (rootCodeCoordinates i) = rootCoord i at hround
    have heq := congrArg doubledCodeInverse (hround.trans hi)
    simpa only [doubled_code_left_inverse] using heq
  · rintro ⟨i, rfl⟩
    constructor
    · exact (code_lattice_iff_binary_code _).mpr (existing_roots_have_code_parity i)
    · exact existing_roots_have_code_norm i

/-- The entire standard shortest-vector set is exactly the existing 240 roots. -/
noncomputable def standardShortestEquiv : Fin 240 ≃
    {v : Fin 8 → ℤ // IsDoubledE8 v ∧ integerSquaredNorm v = 8} :=
  Equiv.ofBijective (fun i => ⟨rootCoord i, existing_root_is_shortest i⟩) (by
    constructor
    · intro i j h
      exact existing_root_coordinates_injective (congrArg Subtype.val h)
    · rintro ⟨v, hv, hn⟩
      obtain ⟨i, hi⟩ := standard_root_exhaustion v hv hn
      exact ⟨i, Subtype.ext hi⟩)

noncomputable def codeShortestEquiv : Fin 240 ≃
    {v : Fin 8 → ℤ // IsCodeLattice v ∧ integerSquaredNorm v = 4} :=
  Equiv.ofBijective
    (fun i => ⟨rootCodeCoordinates i, (code_shortest_vectors_iff _).mpr ⟨i, rfl⟩⟩) (by
      constructor
      · intro i j h
        apply existing_root_coordinates_injective
        have hi : doubledCodeMap (rootCodeCoordinates i) = rootCoord i :=
          existing_roots_code_round_trip i
        have hj : doubledCodeMap (rootCodeCoordinates j) = rootCoord j :=
          existing_roots_code_round_trip j
        exact hi.symm.trans ((congrArg doubledCodeMap (congrArg Subtype.val h)).trans hj)
      · rintro ⟨v, hv, hn⟩
        obtain ⟨i, hi⟩ := (code_shortest_vectors_iff v).mp ⟨hv, hn⟩
        exact ⟨i, Subtype.ext hi⟩)

theorem standard_shortest_vector_count :
    Nat.card {v : Fin 8 → ℤ // IsDoubledE8 v ∧ integerSquaredNorm v = 8} = 240 := by
  rw [← Nat.card_congr standardShortestEquiv]
  simp

theorem code_shortest_vector_count :
    Nat.card {v : Fin 8 → ℤ // IsCodeLattice v ∧ integerSquaredNorm v = 4} = 240 := by
  rw [← Nat.card_congr codeShortestEquiv]
  simp

theorem root_word_append (a b : List (Fin 8)) (i : Fin 240) :
    Continuance.NumberOcean.run rootReflectionStep (a ++ b) i =
      Continuance.NumberOcean.run rootReflectionStep b
        (Continuance.NumberOcean.run rootReflectionStep a i) := by
  induction a generalizing i with
  | nil => rfl
  | cons g rest ih => exact ih _

/-- Every root is reached by the original eight coordinate-checked generators. -/
theorem eight_generators_reach_every_root (i : Fin 240) :
    ∃ word : List (Fin 8), Continuance.NumberOcean.run rootReflectionStep word 0 = i := by
  have h : ∀ n, ∀ j : Fin 240, rootOrbitDistance j = n →
      ∃ word : List (Fin 8), Continuance.NumberOcean.run rootReflectionStep word 0 = j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro j hj
        by_cases hz : j = 0
        · subst j; exact ⟨[], rfl⟩
        · obtain ⟨hd, hs⟩ := root_orbit_parent_step j hz
          obtain ⟨word, hw⟩ := ih (rootOrbitDistance (rootOrbitParent j))
            (by simpa [hj] using hd) (rootOrbitParent j) rfl
          refine ⟨word ++ [rootOrbitGenerator j], ?_⟩
          rw [root_word_append, hw]
          exact hs
  exact h (rootOrbitDistance i) i rfl

end Continuance.GRG
