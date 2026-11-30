import Continuance.SpinReadout.ProperRotationAxis

/-!
# PUB05 Theorem 4.2: frame for the fixed-axis hidden direction

For a unit fixed axis `n` and a nonzero normal `k` perpendicular to it,
the columns `n`, `k`, and `n × k` form a proper invertible frame. This
supports the remaining arbitrary-rotation hidden-direction argument.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder

/-- Columns are the rotation axis, common normal, and their cross
product. -/
def axisNormalFrame (n k : Bloch3) : Correlation3 :=
  fun i => ![n i, k i, cross3 n k i]

theorem dot3_cross_left (n k : Bloch3) :
    dot3 n (cross3 n k) = 0 := by
  simp [dot3, cross3, Fin.sum_univ_three]
  ring

theorem dot3_cross_right (n k : Bloch3) :
    dot3 k (cross3 n k) = 0 := by
  simp [dot3, cross3, Fin.sum_univ_three]
  ring

theorem cross3_squared_length (n k : Bloch3) :
    squaredLength3 (cross3 n k) =
      squaredLength3 n * squaredLength3 k - (dot3 n k) ^ 2 := by
  simp [squaredLength3, cross3, dot3, Fin.sum_univ_three]
  ring

/-- The frame determinant is the Gram determinant of `n` and `k`.
It remains valid without unit-length or perpendicular assumptions. -/
theorem axis_normal_frame_det (n k : Bloch3) :
    (axisNormalFrame n k).det =
      squaredLength3 n * squaredLength3 k - (dot3 n k) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [axisNormalFrame, cross3, squaredLength3, dot3,
    Fin.sum_univ_three]
  ring

theorem axis_normal_frame_det_of_unit_perp (n k : Bloch3)
    (hunit : squaredLength3 n = 1) (hperp : dot3 k n = 0) :
    (axisNormalFrame n k).det = squaredLength3 k := by
  rw [axis_normal_frame_det, hunit]
  have hsym : dot3 n k = dot3 k n := by
    simp [dot3, Fin.sum_univ_three]
    ring
  rw [hsym, hperp]
  ring

theorem axis_normal_frame_det_ne_zero (n k : Bloch3)
    (hunit : squaredLength3 n = 1) (hperp : dot3 k n = 0)
    (hk : k ≠ 0) :
    (axisNormalFrame n k).det ≠ 0 := by
  rw [axis_normal_frame_det_of_unit_perp n k hunit hperp]
  intro hzero
  exact hk ((squared_length3_eq_zero_iff k).mp hzero)

/-- The fixed-axis frame has mutually orthogonal columns. The two
perpendicular columns have the same squared length. -/
theorem axis_normal_frame_gram (n k : Bloch3)
    (hunit : squaredLength3 n = 1) (hperp : dot3 k n = 0) :
    (axisNormalFrame n k).transpose * axisNormalFrame n k =
      Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) := by
  have hdot : dot3 n k = 0 := by
    have hsym : dot3 n k = dot3 k n := by
      simp [dot3, Fin.sum_univ_three]
      ring
    rw [hsym, hperp]
  have hcross : squaredLength3 (cross3 n k) = squaredLength3 k := by
    rw [cross3_squared_length, hunit, hdot]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisNormalFrame, Matrix.mul_apply,
      Matrix.transpose_apply, squaredLength3, dot3, cross3,
      Fin.sum_univ_three] at * <;>
    nlinarith

/-- In the fixed-axis frame, the source common-normal witness is
diagonal: positive on the axis and cross-product columns, negative on
the normal column. -/
theorem two_axis_witness_in_frame (n k : Bloch3)
    (hperp : dot3 k n = 0) :
    twoAxisWitness k * axisNormalFrame n k =
      axisNormalFrame n k *
        Matrix.diagonal (![dot3 k k, -(dot3 k k), dot3 k k]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoAxisWitness, axisNormalFrame, Matrix.mul_apply,
      Matrix.diagonal, dot3, cross3, Fin.sum_univ_three] at * <;>
    nlinarith [congrArg (fun x : ℝ => 2 * k 0 * x) hperp,
      congrArg (fun x : ℝ => 2 * k 1 * x) hperp,
      congrArg (fun x : ℝ => 2 * k 2 * x) hperp]

/-- Coordinates of an arbitrary preparation in the fixed-axis frame. -/
noncomputable def frameConjugate (R : Correlation3) (n k : Bloch3) :
    Correlation3 :=
  (axisNormalFrame n k)⁻¹ * R * axisNormalFrame n k

theorem frame_conjugate_transport (R : Correlation3) (n k : Bloch3)
    (hF : (axisNormalFrame n k).det ≠ 0) :
    axisNormalFrame n k * frameConjugate R n k =
      R * axisNormalFrame n k := by
  have hunit : IsUnit (axisNormalFrame n k).det :=
    isUnit_iff_ne_zero.mpr hF
  simp [frameConjugate, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit]

theorem frame_conjugate_first_column (R : Correlation3) (n k : Bloch3)
    (hF : (axisNormalFrame n k).det ≠ 0)
    (hfixed : R.mulVec n = n) :
    (frameConjugate R n k).mulVec (![1, 0, 0] : Bloch3) =
      ![1, 0, 0] := by
  let F := axisNormalFrame n k
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hFe : F.mulVec (![1, 0, 0] : Bloch3) = n := by
    funext i
    fin_cases i <;>
      simp [F, axisNormalFrame, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hconj : frameConjugate R n k = F⁻¹ * (R * F) := by
    simp [frameConjugate, F, Matrix.mul_assoc]
  rw [hconj]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hFe, hfixed]
  calc
    F⁻¹.mulVec n = F⁻¹.mulVec (F.mulVec (![1, 0, 0] : Bloch3)) := by rw [hFe]
    _ = ![1, 0, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F hunit,
        Matrix.one_mulVec]

theorem frame_conjugate_det_one (R : Correlation3) (n k : Bloch3)
    (hF : (axisNormalFrame n k).det ≠ 0) (hdet : R.det = 1) :
    (frameConjugate R n k).det = 1 := by
  let F := axisNormalFrame n k
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  calc
    (frameConjugate R n k).det = F⁻¹.det * R.det * F.det := by
      simp [frameConjugate, F, Matrix.det_mul]
    _ = 1 := by
      rw [hdet, mul_one, Matrix.det_nonsing_inv_mul_det F hunit]

theorem frame_conjugate_preserves_gram (R : Correlation3)
    (n k : Bloch3)
    (hunit : squaredLength3 n = 1) (hperp : dot3 k n = 0)
    (hF : (axisNormalFrame n k).det ≠ 0)
    (horth : R.transpose * R = 1) :
    (frameConjugate R n k).transpose *
      Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) *
      frameConjugate R n k =
        Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) := by
  let F := axisNormalFrame n k
  let Q := frameConjugate R n k
  have hGram : F.transpose * F =
      Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) :=
    axis_normal_frame_gram n k hunit hperp
  have htransport : F * Q = R * F :=
    frame_conjugate_transport R n k hF
  change Q.transpose *
    Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) * Q =
      Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k])
  calc
    Q.transpose *
        Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) * Q =
        (F * Q).transpose * (F * Q) := by
          rw [← hGram, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = (R * F).transpose * (R * F) := by rw [htransport]
    _ = F.transpose * (R.transpose * R) * F := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k]) := by
      rw [horth, Matrix.mul_one, hGram]

/-- In a weighted orthogonal frame, fixing the first coordinate
also forces the first row to be fixed. -/
theorem weighted_fixed_first_row (Q : Correlation3) (q : ℝ)
    (hcol : Q.mulVec (![1, 0, 0] : Bloch3) = ![1, 0, 0])
    (hmetric : Q.transpose * Matrix.diagonal (![1, q, q]) * Q =
      Matrix.diagonal (![1, q, q])) :
    Q 0 0 = 1 ∧ Q 1 0 = 0 ∧ Q 2 0 = 0 ∧
      Q 0 1 = 0 ∧ Q 0 2 = 0 := by
  have h00 : Q 0 0 = 1 := by
    have h := congrArg (fun v : Bloch3 => v 0) hcol
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have h10 : Q 1 0 = 0 := by
    have h := congrArg (fun v : Bloch3 => v 1) hcol
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have h20 : Q 2 0 = 0 := by
    have h := congrArg (fun v : Bloch3 => v 2) hcol
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have h01 : Q 0 1 = 0 := by
    have h := congrArg (fun M : Correlation3 => M 0 1) hmetric
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
      Fin.sum_univ_three, h00, h10, h20] at h
    exact h
  have h02 : Q 0 2 = 0 := by
    have h := congrArg (fun M : Correlation3 => M 0 2) hmetric
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
      Fin.sum_univ_three, h00, h10, h20] at h
    exact h
  exact ⟨h00, h10, h20, h01, h02⟩

/-- An orientation-preserving matrix that fixes the first vector and
preserves the weighted frame metric acts as a planar rotation on the
last two coordinates. -/
theorem weighted_fixed_lower_block (Q : Correlation3) (q : ℝ)
    (hq : q ≠ 0)
    (hcol : Q.mulVec (![1, 0, 0] : Bloch3) = ![1, 0, 0])
    (hmetric : Q.transpose * Matrix.diagonal (![1, q, q]) * Q =
      Matrix.diagonal (![1, q, q]))
    (hdet : Q.det = 1) :
    Q 1 1 = Q 2 2 ∧ Q 1 2 = - Q 2 1 := by
  obtain ⟨h00, h10, h20, h01, h02⟩ :=
    weighted_fixed_first_row Q q hcol hmetric
  have hnorm : Q 1 1 ^ 2 + Q 2 1 ^ 2 = 1 := by
    have h := congrArg (fun M : Correlation3 => M 1 1) hmetric
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
      Fin.sum_univ_three, h01] at h
    have h' : q * (Q 1 1 ^ 2 + Q 2 1 ^ 2) = q * 1 := by
      nlinarith
    exact mul_left_cancel₀ hq h'
  have hcross : Q 1 1 * Q 1 2 + Q 2 1 * Q 2 2 = 0 := by
    have h := congrArg (fun M : Correlation3 => M 1 2) hmetric
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
      Fin.sum_univ_three, h01, h02] at h
    have h' : q * (Q 1 1 * Q 1 2 + Q 2 1 * Q 2 2) = q * 0 := by
      nlinarith
    exact mul_left_cancel₀ hq h'
  have hdet' : Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 = 1 := by
    rw [Matrix.det_fin_three] at hdet
    simp [h00, h10, h20, h01, h02] at hdet
    nlinarith
  constructor
  · linear_combination
      -(Q 1 1) * hdet' + (Q 2 2) * hnorm -
        (Q 2 1) * hcross
  · linear_combination
      -(Q 1 2) * hnorm + (Q 1 1) * hcross -
        (Q 2 1) * hdet'

theorem weighted_witness_record_symmetric (Q : Correlation3) (q : ℝ)
    (h00 : Q 0 0 = 1) (h10 : Q 1 0 = 0) (h20 : Q 2 0 = 0)
    (h01 : Q 0 1 = 0) (h02 : Q 0 2 = 0)
    (hdiag : Q 1 1 = Q 2 2) (hskew : Q 1 2 = -Q 2 1) :
    (Matrix.diagonal (![1, q, q]) * Q *
      Matrix.diagonal (![q, -q, q])).transpose =
        Matrix.diagonal (![1, q, q]) * Q *
          Matrix.diagonal (![q, -q, q]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.mul_apply, Matrix.transpose_apply,
      h00, h10, h20, h01, h02, hdiag, hskew]

/-- A proper rotation fixing `n` hides the source common-normal
witness whenever `k` is perpendicular to `n`. This is the arbitrary
rotation bridge needed for the three-setting lower bound. -/
theorem proper_rotation_hides_common_normal
    (R : Correlation3) (n k : Bloch3)
    (horth : R.transpose * R = 1) (hdet : R.det = 1)
    (hfixed : R.mulVec n = n)
    (hunit : squaredLength3 n = 1)
    (hperp : dot3 k n = 0) (hk : k ≠ 0) :
    orientedCorrelation (R * twoAxisWitness k) = 0 := by
  let F := axisNormalFrame n k
  let Q := frameConjugate R n k
  let D : Correlation3 :=
    Matrix.diagonal (![1, squaredLength3 k, squaredLength3 k])
  let B : Correlation3 :=
    Matrix.diagonal (![dot3 k k, -(dot3 k k), dot3 k k])
  let S := twoAxisWitness k
  have hF : F.det ≠ 0 :=
    axis_normal_frame_det_ne_zero n k hunit hperp hk
  have hFunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hFtunit : IsUnit F.transpose.det := by
    rw [Matrix.det_transpose]
    exact hFunit
  have hGram : F.transpose * F = D :=
    axis_normal_frame_gram n k hunit hperp
  have hSframe : S * F = F * B :=
    two_axis_witness_in_frame n k hperp
  have hRframe : F * Q = R * F :=
    frame_conjugate_transport R n k hF
  have hQcol : Q.mulVec (![1, 0, 0] : Bloch3) = ![1, 0, 0] :=
    frame_conjugate_first_column R n k hF hfixed
  have hQmetric : Q.transpose * D * Q = D :=
    frame_conjugate_preserves_gram R n k hunit hperp hF horth
  have hQdet : Q.det = 1 :=
    frame_conjugate_det_one R n k hF hdet
  obtain ⟨h00, h10, h20, h01, h02⟩ :=
    weighted_fixed_first_row Q (squaredLength3 k) hQcol hQmetric
  have hq : squaredLength3 k ≠ 0 := by
    intro hz
    exact hk ((squared_length3_eq_zero_iff k).mp hz)
  obtain ⟨hdiag, hskew⟩ := weighted_fixed_lower_block Q
    (squaredLength3 k) hq hQcol hQmetric hQdet
  have hB : B = Matrix.diagonal
      (![squaredLength3 k, -(squaredLength3 k), squaredLength3 k]) := by
    have hq' : dot3 k k = squaredLength3 k := by
      simp [dot3, squaredLength3, Fin.sum_univ_three, pow_two]
    simp [B, hq']
  have hDBsym : (D * Q * B).transpose = D * Q * B := by
    rw [hB]
    exact weighted_witness_record_symmetric Q (squaredLength3 k)
      h00 h10 h20 h01 h02 hdiag hskew
  have hframe : F.transpose * (R * S) * F = D * Q * B := by
    calc
      F.transpose * (R * S) * F = F.transpose * (R * (S * F)) := by
        simp only [Matrix.mul_assoc]
      _ = F.transpose * (R * (F * B)) := by rw [hSframe]
      _ = F.transpose * ((R * F) * B) := by rw [Matrix.mul_assoc]
      _ = F.transpose * ((F * Q) * B) := by rw [hRframe]
      _ = (F.transpose * F) * Q * B := by
        simp only [Matrix.mul_assoc]
      _ = D * Q * B := by rw [hGram]
  have hframeSym :
      (F.transpose * (R * S) * F).transpose =
        F.transpose * (R * S) * F := by
    rw [hframe]
    exact hDBsym
  have hconj : F.transpose * (R * S).transpose * F =
      F.transpose * (R * S) * F := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
      using hframeSym
  have hleft : (R * S).transpose * F = (R * S) * F := by
    have h := congrArg (fun M : Correlation3 => F.transpose⁻¹ * M) hconj
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul F.transpose hFtunit]
      using h
  have hSym : (R * S).transpose = R * S := by
    have h := congrArg (fun M : Correlation3 => M * F⁻¹) hleft
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv F hFunit] using h
  exact (oriented_correlation_zero_iff_symmetric _).mpr hSym

/-- The relative product of two proper preparations remains a proper
rotation. -/
theorem proper_relative_rotation_properties
    (R₀ R₁ : Correlation3)
    (horth₀ : R₀.transpose * R₀ = 1)
    (horth₁ : R₁.transpose * R₁ = 1)
    (hdet₀ : R₀.det = 1) (hdet₁ : R₁.det = 1) :
    (R₁ * R₀.transpose).transpose * (R₁ * R₀.transpose) = 1 ∧
      (R₁ * R₀.transpose).det = 1 := by
  have horth₀' : R₀ * R₀.transpose = 1 :=
    (mul_eq_one_comm).mpr horth₀
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (R₀ * R₁.transpose) * (R₁ * R₀.transpose) =
          R₀ * (R₁.transpose * R₁) * R₀.transpose := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [horth₁, Matrix.mul_one, horth₀']
  · rw [Matrix.det_mul, Matrix.det_transpose, hdet₀, hdet₁, one_mul]

/-- Any three proper fixed first-spin preparations leave distinct
positive trace-one states with the same complete vector histories. -/
theorem three_preparations_noninjective_physical
    (R₀ R₁ R₂ : Correlation3)
    (horth₀ : R₀.transpose * R₀ = 1)
    (horth₁ : R₁.transpose * R₁ = 1)
    (horth₂ : R₂.transpose * R₂ = 1)
    (hdet₀ : R₀.det = 1) (hdet₁ : R₁.det = 1)
    (hdet₂ : R₂.det = 1) :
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
          (correlationBlochOf ρ₁) phase) ∧
      (∀ phase,
        preparedHistory R₂ (firstBlochOf ρ₀) (secondBlochOf ρ₀)
          (correlationBlochOf ρ₀) phase =
        preparedHistory R₂ (firstBlochOf ρ₁) (secondBlochOf ρ₁)
          (correlationBlochOf ρ₁) phase) := by
  let Q₁ := R₁ * R₀.transpose
  let Q₂ := R₂ * R₀.transpose
  obtain ⟨horthQ₁, hdetQ₁⟩ :=
    proper_relative_rotation_properties R₀ R₁
      horth₀ horth₁ hdet₀ hdet₁
  obtain ⟨horthQ₂, hdetQ₂⟩ :=
    proper_relative_rotation_properties R₀ R₂
      horth₀ horth₂ hdet₀ hdet₂
  obtain ⟨n₁, hunit₁, hfixed₁⟩ :=
    proper_rotation_exists_unit_axis Q₁ horthQ₁ hdetQ₁
  obtain ⟨n₂, hunit₂, hfixed₂⟩ :=
    proper_rotation_exists_unit_axis Q₂ horthQ₂ hdetQ₂
  obtain ⟨k, hk, hk₁, hk₂⟩ :=
    exists_nonzero_common_normal n₁ n₂
  let S := twoAxisWitness k
  let T := R₀.transpose * S
  have horth₀' : R₀ * R₀.transpose = 1 :=
    (mul_eq_one_comm).mpr horth₀
  have hfirst : R₀ * T = S := by
    simp [T, ← Matrix.mul_assoc, horth₀']
  have hsecond : R₁ * T = Q₁ * S := by
    change R₁ * (R₀.transpose * S) = (R₁ * R₀.transpose) * S
    rw [Matrix.mul_assoc]
  have hthird : R₂ * T = Q₂ * S := by
    change R₂ * (R₀.transpose * S) = (R₂ * R₀.transpose) * S
    rw [Matrix.mul_assoc]
  have hTne : T ≠ 0 := by
    intro hz
    exact (two_axis_witness_nonzero k hk) (by
      change S = 0
      rw [← hfirst, hz, mul_zero])
  have hhidden₀ : orientedCorrelation (R₀ * T) = 0 := by
    rw [hfirst]
    exact (oriented_correlation_zero_iff_symmetric S).mpr
      (two_axis_witness_symmetric k)
  have hhidden₁ : orientedCorrelation (R₁ * T) = 0 := by
    rw [hsecond]
    exact proper_rotation_hides_common_normal Q₁ n₁ k
      horthQ₁ hdetQ₁ hfixed₁ hunit₁ hk₁ hk
  have hhidden₂ : orientedCorrelation (R₂ * T) = 0 := by
    rw [hthird]
    exact proper_rotation_hides_common_normal Q₂ n₂ k
      horthQ₂ hdetQ₂ hfixed₂ hunit₂ hk₂ hk
  exact three_hidden_directions_have_physical_witnesses
    R₀ R₁ R₂ T hTne hhidden₀ hhidden₁ hhidden₂

end Continuance.SpinReadout
