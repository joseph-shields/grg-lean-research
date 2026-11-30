import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/-!
# Independent coordinates of a real skew matrix

A skew matrix is determined by its strictly upper-triangular entries.
The explicit linear equivalence below proves the dimension clause of
PUB03 Corollary 3.3 without a numerical rank computation.
-/

namespace Continuance.TidalReconstruction

/-- The real vector space of constant skew records in dimension `d`. -/
def skewRecordSpace (dimension : ℕ) :
    Submodule ℝ (Matrix (Fin dimension) (Fin dimension) ℝ) where
  carrier := {record | record.transpose = -record}
  zero_mem' := by simp
  add_mem' := by
    intro first second first_skew second_skew
    change first.transpose = -first at first_skew
    change second.transpose = -second at second_skew
    change (first + second).transpose = -(first + second)
    simp only [Matrix.transpose_add, first_skew, second_skew, neg_add]
  smul_mem' := by
    intro scalar record skew
    change record.transpose = -record at skew
    change (scalar • record).transpose = -(scalar • record)
    simp only [Matrix.transpose_smul, skew, smul_neg]

/-- Strictly upper-triangular index pairs. -/
abbrev UpperSkewPair (dimension : ℕ) :=
  {pair : Fin dimension × Fin dimension // pair.1 < pair.2}

/-- The diagonal of a real skew matrix vanishes. -/
theorem skew_record_diagonal_zero {dimension : ℕ}
    (record : skewRecordSpace dimension) (index : Fin dimension) :
    record.val index index = 0 := by
  have skew := congrArg (fun matrix => matrix index index) record.property
  change record.val index index = -record.val index index at skew
  linarith

/-- Free upper-triangular entries reconstruct the entire skew matrix. -/
def skewRecordFromUpper {dimension : ℕ}
    (entries : UpperSkewPair dimension → ℝ) :
    skewRecordSpace dimension :=
  ⟨fun row column =>
      if upper : row < column then entries ⟨(row, column), upper⟩
      else if lower : column < row then -entries ⟨(column, row), lower⟩
      else 0, by
    apply Matrix.ext
    intro row column
    change (if upper : column < row then _ else _) =
      -(if upper : row < column then _ else _)
    by_cases upper : row < column
    · simp [upper, not_lt.mpr upper.le]
    · by_cases lower : column < row
      · simp [upper, lower]
      · simp [upper, lower]⟩

/-- The upper triangle supplies exactly one independent real
coordinate for each unordered pair of distinct indices. -/
def skewRecordUpperEquiv (dimension : ℕ) :
    skewRecordSpace dimension ≃ₗ[ℝ] (UpperSkewPair dimension → ℝ) where
  toFun record pair := record.val pair.val.1 pair.val.2
  invFun := skewRecordFromUpper
  left_inv := by
    intro record
    apply Subtype.ext
    apply Matrix.ext
    intro row column
    by_cases upper : row < column
    · simp [skewRecordFromUpper, upper]
    · by_cases lower : column < row
      · have skew := congrArg (fun matrix => matrix row column) record.property
        change record.val column row = -record.val row column at skew
        simp [skewRecordFromUpper, upper, lower, skew]
      · have equal : row = column := le_antisymm
          (le_of_not_gt lower) (le_of_not_gt upper)
        subst column
        simp [skewRecordFromUpper, skew_record_diagonal_zero]
  right_inv := by
    intro entries
    funext pair
    simp [skewRecordFromUpper, pair.property]
  map_add' := by intro first second; rfl
  map_smul' := by intro scalar record; rfl

/-- There are `d choose 2` strictly upper-triangular positions. -/
theorem upper_skew_pair_card (dimension : ℕ) :
    Fintype.card (UpperSkewPair dimension) = dimension.choose 2 := by
  simpa [UpperSkewPair, Fintype.card_subtype, Finset.univ_product_univ]
    using Finset.card_product_filter_lt
      (s := (Finset.univ : Finset (Fin dimension)))

/-- The ambiguity space in Corollary 3.3 has dimension `d(d-1)/2`. -/
theorem skew_record_space_finrank (dimension : ℕ) :
    Module.finrank ℝ (skewRecordSpace dimension) =
      dimension * (dimension - 1) / 2 := by
  rw [(skewRecordUpperEquiv dimension).finrank_eq]
  rw [Module.finrank_fintype_fun_eq_card, upper_skew_pair_card,
    Nat.choose_two_right]

end Continuance.TidalReconstruction
