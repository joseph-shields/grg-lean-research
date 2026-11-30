import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# PUB05 Proposition 3.1: free first-spin readout class

This module formalizes the manuscript's Bloch-coordinate free-history
map and its observable kernel. The derivation of that map from the
Pauli/swap Hamiltonian and positivity of every physical perturbation
are separate obligations.
-/

namespace Continuance.SpinReadout

abbrev Bloch3 := Fin 3 → ℝ
abbrev Correlation3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The source's orientation convention for the antisymmetric
correlation record. -/
noncomputable def orientedCorrelation (T : Correlation3) : Bloch3 :=
  ![(T 2 1 - T 1 2) / 2,
    (T 0 2 - T 2 0) / 2,
    (T 1 0 - T 0 1) / 2]

/-- The exact Bloch-coordinate history printed in the manuscript. -/
noncomputable def freeHistory
    (a b : Bloch3) (T : Correlation3) (phase : ℝ) : Bloch3 :=
  fun i => (1 + Real.cos phase) / 2 * a i +
    (1 - Real.cos phase) / 2 * b i +
    Real.sin phase * orientedCorrelation T i

/-- The initial phase reads the first marginal Bloch vector. -/
theorem free_history_zero (a b : Bloch3) (T : Correlation3) :
    freeHistory a b T 0 = a := by
  funext i
  simp [freeHistory]

/-- A half-period reads the second marginal Bloch vector. -/
theorem free_history_pi (a b : Bloch3) (T : Correlation3) :
    freeHistory a b T Real.pi = b := by
  funext i
  simp [freeHistory]

/-- A quarter-period reads the mean marginal plus the oriented
antisymmetric correlation record. -/
theorem free_history_pi_half (a b : Bloch3) (T : Correlation3) :
    freeHistory a b T (Real.pi / 2) =
      fun i => (a i + b i) / 2 + orientedCorrelation T i := by
  funext i
  simp [freeHistory]
  ring

/-- Three phases recover exactly the two marginals and the
antisymmetric correlation record. -/
theorem free_history_three_phase_inverse
    (a b : Bloch3) (T : Correlation3) :
    a = freeHistory a b T 0 ∧
    b = freeHistory a b T Real.pi ∧
    orientedCorrelation T =
      (fun i => freeHistory a b T (Real.pi / 2) i -
        (freeHistory a b T 0 i + freeHistory a b T Real.pi i) / 2) := by
  simp [free_history_zero, free_history_pi, free_history_pi_half]

/-- Two Bloch-coordinate states give the same entire free vector
history exactly when their two marginals and antisymmetric records
agree. -/
theorem free_history_equal_iff
    (a₁ b₁ a₂ b₂ : Bloch3) (T₁ T₂ : Correlation3) :
    (∀ phase, freeHistory a₁ b₁ T₁ phase =
        freeHistory a₂ b₂ T₂ phase) ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧
        orientedCorrelation T₁ = orientedCorrelation T₂ := by
  constructor
  · intro equal
    have ha : a₁ = a₂ := by
      simpa [free_history_zero] using equal 0
    have hb : b₁ = b₂ := by
      simpa [free_history_pi] using equal Real.pi
    have hmid := equal (Real.pi / 2)
    rw [free_history_pi_half, free_history_pi_half, ha, hb] at hmid
    have hc : orientedCorrelation T₁ = orientedCorrelation T₂ := by
      funext i
      have h := congrArg (fun v : Bloch3 => v i) hmid
      linarith
    exact ⟨ha, hb, hc⟩
  · rintro ⟨rfl, rfl, hc⟩ phase
    funext i
    simp only [freeHistory]
    rw [hc]

/-- Zero antisymmetric record is exactly matrix symmetry. -/
theorem oriented_correlation_zero_iff_symmetric (T : Correlation3) :
    orientedCorrelation T = 0 ↔ T.transpose = T := by
  constructor
  · intro h
    have h0 := congrArg (fun v : Bloch3 => v 0) h
    have h1 := congrArg (fun v : Bloch3 => v 1) h
    have h2 := congrArg (fun v : Bloch3 => v 2) h
    simp [orientedCorrelation] at h0 h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.transpose_apply] <;> linarith
  · intro h
    funext i
    fin_cases i <;>
      simp [orientedCorrelation] at * <;>
      have := congrArg (fun M : Correlation3 => M 0 1) h <;>
      have := congrArg (fun M : Correlation3 => M 0 2) h <;>
      have := congrArg (fun M : Correlation3 => M 1 2) h <;>
      simp [Matrix.transpose_apply] at * <;> linarith

/-- The oriented correlation record is linear in a difference of
correlation matrices. -/
theorem oriented_correlation_sub (T₁ T₂ : Correlation3) :
    orientedCorrelation (T₁ - T₂) =
      orientedCorrelation T₁ - orientedCorrelation T₂ := by
  funext i
  fin_cases i <;>
    simp [orientedCorrelation, Matrix.sub_apply, Pi.sub_apply] <;>
    ring

/-- Equality of oriented records is exactly symmetry of the
correlation difference. -/
theorem oriented_correlation_equal_iff_symmetric_difference
    (T₁ T₂ : Correlation3) :
    orientedCorrelation T₁ = orientedCorrelation T₂ ↔
      (T₁ - T₂).transpose = T₁ - T₂ := by
  rw [← oriented_correlation_zero_iff_symmetric,
    oriented_correlation_sub, sub_eq_zero]

/-- The complete Bloch-coordinate free-history equivalence can be
stated directly as a symmetric correlation difference. -/
theorem free_history_equal_iff_symmetric_difference
    (a₁ b₁ a₂ b₂ : Bloch3) (T₁ T₂ : Correlation3) :
    (∀ phase, freeHistory a₁ b₁ T₁ phase =
        freeHistory a₂ b₂ T₂ phase) ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧
        (T₁ - T₂).transpose = T₁ - T₂ := by
  rw [free_history_equal_iff,
    oriented_correlation_equal_iff_symmetric_difference]

/-- Six entries determine a real symmetric three-by-three
correlation matrix. -/
def symmetricFromSix (coordinate : Fin 6 → ℝ) : Correlation3 :=
  ![![coordinate 0, coordinate 3, coordinate 4],
    ![coordinate 3, coordinate 1, coordinate 5],
    ![coordinate 4, coordinate 5, coordinate 2]]

/-- Read the six independent diagonal and upper-triangle entries. -/
def symmetricCoordinates (T : Correlation3) : Fin 6 → ℝ :=
  ![T 0 0, T 1 1, T 2 2, T 0 1, T 0 2, T 1 2]

theorem symmetric_from_six_is_symmetric (coordinate : Fin 6 → ℝ) :
    (symmetricFromSix coordinate).transpose =
      symmetricFromSix coordinate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rfl

theorem symmetric_coordinates_from_six (coordinate : Fin 6 → ℝ) :
    symmetricCoordinates (symmetricFromSix coordinate) = coordinate := by
  funext i
  fin_cases i <;> rfl

theorem symmetric_from_six_coordinates
    (T : Correlation3) (symmetric : T.transpose = T) :
    symmetricFromSix (symmetricCoordinates T) = T := by
  have h01 := congrArg (fun M : Correlation3 => M 0 1) symmetric
  have h02 := congrArg (fun M : Correlation3 => M 0 2) symmetric
  have h12 := congrArg (fun M : Correlation3 => M 1 2) symmetric
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetricFromSix, symmetricCoordinates, Matrix.transpose_apply] at * <;>
    linarith

/-- The invisible symmetric sector has exactly six independent
real coordinates: this gives both construction and uniqueness. -/
theorem six_symmetric_correlation_parameters :
    (∀ coordinate : Fin 6 → ℝ,
      (symmetricFromSix coordinate).transpose =
        symmetricFromSix coordinate ∧
      symmetricCoordinates (symmetricFromSix coordinate) = coordinate) ∧
    (∀ T : Correlation3, T.transpose = T →
      symmetricFromSix (symmetricCoordinates T) = T) := by
  exact ⟨fun coordinate =>
    ⟨symmetric_from_six_is_symmetric coordinate,
      symmetric_coordinates_from_six coordinate⟩,
    symmetric_from_six_coordinates⟩

end Continuance.SpinReadout
