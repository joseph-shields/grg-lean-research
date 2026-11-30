import Continuance.SpinReadout.RankLadder
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# PUB05 Theorem 4.2: fixed axes of proper three-dimensional rotations

The determinant argument below is the first bridge from an arbitrary
proper rotation to the axis data used in the lower-bound proof.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

/-- A proper orthogonal real three-by-three matrix has determinant
zero after subtracting the identity. The odd dimension is essential. -/
theorem proper_rotation_sub_one_det_zero (R : Correlation3)
    (horth : R.transpose * R = 1) (hdet : R.det = 1) :
    (R - 1).det = 0 := by
  have hprod : R.transpose * (R - 1) = 1 - R.transpose := by
    rw [Matrix.mul_sub, horth, Matrix.mul_one]
  have hdetprod : (R.transpose * (R - 1)).det = (R - 1).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet, one_mul]
  have htranspose : (1 - R.transpose).det = (1 - R).det := by
    have hmat : 1 - R.transpose = (1 - R).transpose := by
      rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [hmat, Matrix.det_transpose]
  have hneg : (1 - R).det = - (R - 1).det := by
    have hmatrix : (1 : Correlation3) - R = -(R - 1) := by abel
    rw [hmatrix, Matrix.det_neg]
    norm_num
  rw [hprod, htranspose, hneg] at hdetprod
  linarith

/-- Every proper real three-dimensional rotation fixes a nonzero
vector. This is the algebraic fixed-axis statement before normalization. -/
theorem proper_rotation_exists_fixed_nonzero (R : Correlation3)
    (horth : R.transpose * R = 1) (hdet : R.det = 1) :
    ∃ n : Bloch3, n ≠ 0 ∧ R.mulVec n = n := by
  have hsing := proper_rotation_sub_one_det_zero R horth hdet
  obtain ⟨n, hn, hzero⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := R - 1)).mpr hsing
  refine ⟨n, hn, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hzero
  exact sub_eq_zero.mp hzero

/-- The fixed axis can be normalized to the unit-length convention
used in Lemma 4.1. -/
theorem proper_rotation_exists_unit_axis (R : Correlation3)
    (horth : R.transpose * R = 1) (hdet : R.det = 1) :
    ∃ n : Bloch3, squaredLength3 n = 1 ∧ R.mulVec n = n := by
  obtain ⟨v, hv, hfixed⟩ :=
    proper_rotation_exists_fixed_nonzero R horth hdet
  have hnonneg : 0 ≤ squaredLength3 v := by
    simp only [squaredLength3, Fin.sum_univ_three]
    positivity
  have hpos : 0 < squaredLength3 v := by
    rcases hnonneg.eq_or_lt with hzero | hpositive
    · exact False.elim (hv ((squared_length3_eq_zero_iff v).mp hzero.symm))
    · exact hpositive
  let c := (Real.sqrt (squaredLength3 v))⁻¹
  let n : Bloch3 := c • v
  have hscale (a : ℝ) (w : Bloch3) :
      squaredLength3 (a • w) = a ^ 2 * squaredLength3 w := by
    simp [squaredLength3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  have hunit : squaredLength3 n = 1 := by
    rw [show n = c • v from rfl, hscale]
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hpos)]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  refine ⟨n, hunit, ?_⟩
  rw [show n = c • v from rfl, Matrix.mulVec_smul, hfixed]

/-- The rotation of a second preparation relative to a proper first
preparation also has a fixed unit axis. -/
theorem proper_relative_rotation_exists_unit_axis
    (R₀ R₁ : Correlation3)
    (horth₀ : R₀.transpose * R₀ = 1)
    (horth₁ : R₁.transpose * R₁ = 1)
    (hdet₀ : R₀.det = 1) (hdet₁ : R₁.det = 1) :
    ∃ n : Bloch3, squaredLength3 n = 1 ∧
      (R₁ * R₀.transpose).mulVec n = n := by
  have horth₀' : R₀ * R₀.transpose = 1 :=
    (mul_eq_one_comm).mpr horth₀
  have horthrel :
      (R₁ * R₀.transpose).transpose * (R₁ * R₀.transpose) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (R₀ * R₁.transpose) * (R₁ * R₀.transpose) =
          R₀ * (R₁.transpose * R₁) * R₀.transpose := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [horth₁, Matrix.mul_one, horth₀']
  have hdetrel : (R₁ * R₀.transpose).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet₀, hdet₁, one_mul]
  exact proper_rotation_exists_unit_axis _ horthrel hdetrel

/-- A single orthogonal preparation always leaves two distinct
positive trace-one states with the same complete vector history. -/
theorem one_preparation_noninjective_physical
    (R₀ : Correlation3) (horth : R₀ * R₀.transpose = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase,
        preparedHistory R₀ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₀ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  let S := symmetricCorrelation 1 0 0 0 0 0
  let T := R₀.transpose * S
  have hSnonzero : S ≠ 0 := by
    intro hzero
    have h := congrArg (fun M : Correlation3 => M 0 0) hzero
    norm_num [S, symmetricCorrelation] at h
  have htransport : R₀ * T = S := by
    simp [T, ← Matrix.mul_assoc, horth]
  have hTnonzero : T ≠ 0 := by
    intro hzero
    apply hSnonzero
    rw [← htransport, hzero, mul_zero]
  have hhidden : orientedCorrelation (R₀ * T) = 0 := by
    rw [htransport]
    exact (oriented_correlation_zero_iff_symmetric S).mpr
      (symmetric_correlation_transpose 1 0 0 0 0 0)
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hhist, _, _⟩ :=
    three_hidden_directions_have_physical_witnesses
      R₀ R₀ R₀ T hTnonzero hhidden hhidden hhidden
  exact ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hhist⟩

/-- Without a preparation or a history there are already distinct
positive trace-one states. -/
theorem zero_preparations_noninjective_physical :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ := by
  have horth : (1 : Correlation3) * (1 : Correlation3).transpose = 1 := by simp
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, _⟩ :=
    one_preparation_noninjective_physical 1 horth
  exact ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne⟩

/-- The rank-one symmetric matrix made from a fixed vector. -/
def fixedAxisOuter (n : Bloch3) : Correlation3 :=
  fun i j => n i * n j

theorem fixed_axis_outer_symmetric (n : Bloch3) :
    (fixedAxisOuter n).transpose = fixedAxisOuter n := by
  ext i j
  simp [fixedAxisOuter, Matrix.transpose_apply, mul_comm]

theorem fixed_axis_outer_trace (n : Bloch3) :
    (fixedAxisOuter n).trace = squaredLength3 n := by
  rw [Matrix.trace_fin_three]
  simp [fixedAxisOuter, squaredLength3, Fin.sum_univ_three, pow_two]

theorem fixed_axis_outer_nonzero (n : Bloch3) (hn : n ≠ 0) :
    fixedAxisOuter n ≠ 0 := by
  intro hzero
  apply hn
  apply (squared_length3_eq_zero_iff n).mp
  rw [← fixed_axis_outer_trace, hzero, Matrix.trace_zero]

theorem fixed_axis_outer_invariant (R : Correlation3) (n : Bloch3)
    (hfixed : R.mulVec n = n) :
    R * fixedAxisOuter n = fixedAxisOuter n := by
  ext i j
  have hi := congrArg (fun v : Bloch3 => v i) hfixed
  simp only [Matrix.mulVec, dotProduct] at hi
  change (∑ x, R i x * (n x * n j)) = n i * n j
  calc
    _ = (∑ x, R i x * n x) * n j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = n i * n j := by rw [hi]

/-- Two arbitrary proper first-spin preparations cannot distinguish
all positive two-spin states, even with their complete histories. -/
theorem two_preparations_noninjective_physical
    (R₀ R₁ : Correlation3)
    (horth₀ : R₀.transpose * R₀ = 1)
    (horth₁ : R₁.transpose * R₁ = 1)
    (hdet₀ : R₀.det = 1) (hdet₁ : R₁.det = 1) :
    ∃ ρ₀ ρ₁ : PairOperator,
      ρ₀.PosSemidef ∧ ρ₁.PosSemidef ∧
      Matrix.trace ρ₀ = 1 ∧ Matrix.trace ρ₁ = 1 ∧
      ρ₀ ≠ ρ₁ ∧
      (∀ phase,
        preparedHistory R₀ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₀ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₁ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₁ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  have horth₀' : R₀ * R₀.transpose = 1 :=
    (mul_eq_one_comm).mpr horth₀
  obtain ⟨n, hunit, hfixed⟩ :=
    proper_relative_rotation_exists_unit_axis
      R₀ R₁ horth₀ horth₁ hdet₀ hdet₁
  have hn : n ≠ 0 := by
    intro hz
    simp [hz, squaredLength3] at hunit
  let S := fixedAxisOuter n
  let T := R₀.transpose * S
  have hSnonzero : S ≠ 0 := fixed_axis_outer_nonzero n hn
  have h₀ : R₀ * T = S := by
    simp [T, ← Matrix.mul_assoc, horth₀']
  have h₁ : R₁ * T = S := by
    calc
      R₁ * T = (R₁ * R₀.transpose) * S := by
        change R₁ * (R₀.transpose * S) = (R₁ * R₀.transpose) * S
        rw [Matrix.mul_assoc]
      _ = S := fixed_axis_outer_invariant _ n hfixed
  have hTnonzero : T ≠ 0 := by
    intro hz
    apply hSnonzero
    rw [← h₀, hz, mul_zero]
  have hhidden₀ : orientedCorrelation (R₀ * T) = 0 := by
    rw [h₀]
    exact (oriented_correlation_zero_iff_symmetric S).mpr
      (fixed_axis_outer_symmetric n)
  have hhidden₁ : orientedCorrelation (R₁ * T) = 0 := by
    rw [h₁]
    exact (oriented_correlation_zero_iff_symmetric S).mpr
      (fixed_axis_outer_symmetric n)
  obtain ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hh₀, hh₁, _⟩ :=
    three_hidden_directions_have_physical_witnesses
      R₀ R₁ R₁ T hTnonzero hhidden₀ hhidden₁ hhidden₁
  exact ⟨ρ₀, ρ₁, hp₀, hp₁, ht₀, ht₁, hne, hh₀, hh₁⟩

end Continuance.SpinReadout
