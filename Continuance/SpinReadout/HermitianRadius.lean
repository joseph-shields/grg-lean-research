import Continuance.SpinReadout.PositivityProjection
import Mathlib.Analysis.InnerProductSpace.Positive
namespace Continuance.SpinReadout
open scoped ComplexOrder InnerProductSpace
/-! # PUB05 arbitrary-Hermitian positivity radius

The paper uses the Euclidean operator norm: the norm of the matrix as a
continuous linear operator on the four-dimensional complex Hilbert space.
The estimate works for every Hermitian perturbation, with no Pauli-coordinate
restriction. Tracelessness is used separately to obtain trace one.
-/

private abbrev PairHilbert := EuclideanSpace ℂ PairIndex
/-- The matrix operator norm denoted `‖D‖₂` in PUB05 line 72. -/
noncomputable def sourcePairOperatorNorm (D : PairOperator) : ℝ :=
  ‖(D.toEuclideanLin).toContinuousLinearMap‖
private theorem pair_linear_perturb_apply (D : PairOperator) (δ : ℝ) (x : PairHilbert) :
    (((1 : PairOperator) + δ • D).toEuclideanLin) x =
      x + (δ : ℂ) • (D.toEuclideanLin x) := by
  change (Matrix.toEuclideanLin ((1 : PairOperator) + (δ : ℂ) • D)) x = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  change (Matrix.toEuclideanLin (1 : PairOperator)) x +
      (δ : ℂ) • (D.toEuclideanLin x) = _
  congr 1
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
private theorem pair_perturb_pos (D : PairOperator) (hD : D.IsHermitian)
    (δ : ℝ) (hδ : |δ| * sourcePairOperatorNorm D ≤ 1) :
    ((1 : PairOperator) + δ • D).PosSemidef := by
  have hm : ((1 : PairOperator) + δ • D).IsHermitian :=
    Matrix.isHermitian_one.add (hD.smul (isSelfAdjoint_iff.mpr (star_trivial δ)))
  apply Matrix.isPositive_toEuclideanLin_iff.mp
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hm, ?_⟩
  intro x
  rw [pair_linear_perturb_apply, inner_add_left]
  let T : PairHilbert →L[ℂ] PairHilbert := (D.toEuclideanLin).toContinuousLinearMap
  have hBound : ‖D.toEuclideanLin x‖ ≤ sourcePairOperatorNorm D * ‖x‖ := by
    exact T.le_opNorm x
  have hNeg : -((inner ℂ ((δ : ℂ) • D.toEuclideanLin x) x).re) ≤
      |δ| * ‖D.toEuclideanLin x‖ * ‖x‖ := by
    simpa [inner_neg_left, norm_smul, Complex.norm_real, norm_neg] using
      (re_inner_le_norm (𝕜 := ℂ) (-(δ : ℂ) • D.toEuclideanLin x) x)
  have hSmall : |δ| * ‖D.toEuclideanLin x‖ * ‖x‖ ≤ ‖x‖ ^ 2 := by
    calc
      _ ≤ |δ| * (sourcePairOperatorNorm D * ‖x‖) * ‖x‖ := by gcongr
      _ = (|δ| * sourcePairOperatorNorm D) * ‖x‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg (‖x‖))]
  rw [map_add, inner_self_eq_norm_sq]
  change 0 ≤ ‖x‖ ^ 2 + (inner ℂ ((δ : ℂ) • D.toEuclideanLin x) x).re
  linarith
private theorem source_pair_operator_norm_pos {D : PairOperator} (hD : D ≠ 0) :
    0 < sourcePairOperatorNorm D := by
  apply norm_pos_iff.mpr
  intro h
  apply hD
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.toContinuousLinearMap.injective
  simpa using h

/-- Unit operator norm controls both signs of the Hermitian perturbation. -/
private theorem pair_perturb_radius (D : PairOperator) (hD : D.IsHermitian)
    (hD0 : D ≠ 0) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (sourcePairOperatorNorm D)⁻¹) :
    ((1 : PairOperator) + ε • D).PosSemidef ∧
    ((1 : PairOperator) - ε • D).PosSemidef := by
  have hN : 0 < sourcePairOperatorNorm D := source_pair_operator_norm_pos hD0
  have hMul : ε * sourcePairOperatorNorm D < 1 := by
    calc
      _ < (sourcePairOperatorNorm D)⁻¹ * sourcePairOperatorNorm D :=
        mul_lt_mul_of_pos_right hε hN
      _ = 1 := inv_mul_cancel₀ hN.ne'
  constructor
  · apply pair_perturb_pos D hD ε
    simpa [abs_of_pos hε0] using hMul.le
  · have h := pair_perturb_pos D hD (-ε) (by simpa [abs_of_pos hε0] using hMul.le)
    simpa only [neg_smul, sub_eq_add_neg] using h
private theorem pair_perturb_trace (D : PairOperator)
    (htr : Matrix.trace D = 0) (ε : ℝ) :
    Matrix.trace ((1 / 4 : ℝ) • ((1 : PairOperator) + ε • D)) = 1 ∧
    Matrix.trace ((1 / 4 : ℝ) • ((1 : PairOperator) - ε • D)) = 1 := by
  constructor <;>
    simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      htr, Matrix.trace_one, Fintype.card_prod]
noncomputable def sourceHermitianRadiusPlus (D : PairOperator) (ε : ℝ) : PairOperator :=
  (1 / 4 : ℝ) • ((1 : PairOperator) + ε • D)
noncomputable def sourceHermitianRadiusMinus (D : PairOperator) (ε : ℝ) : PairOperator :=
  (1 / 4 : ℝ) • ((1 : PairOperator) - ε • D)

/-- The exact printed radius: for every nonzero traceless Hermitian `D`,
`0 < ε < ‖D‖₂⁻¹` makes both `(I ± εD)/4` density matrices. -/
theorem source_hermitian_radius_density_pair (D : PairOperator)
    (hD : D.IsHermitian) (hD0 : D ≠ 0) (htr : Matrix.trace D = 0)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < (sourcePairOperatorNorm D)⁻¹) :
    (sourceHermitianRadiusPlus D ε).PosSemidef ∧
    Matrix.trace (sourceHermitianRadiusPlus D ε) = 1 ∧
    (sourceHermitianRadiusMinus D ε).PosSemidef ∧
    Matrix.trace (sourceHermitianRadiusMinus D ε) = 1 := by
  obtain ⟨hp, hm⟩ := pair_perturb_radius D hD hD0 ε hε0 hε
  obtain ⟨htp, htm⟩ := pair_perturb_trace D htr ε
  exact ⟨hp.smul (by norm_num), htp, hm.smul (by norm_num), htm⟩
theorem source_hermitian_radius_states_distinct (D : PairOperator)
    (hD0 : D ≠ 0) (ε : ℝ) (hε0 : 0 < ε) :
    sourceHermitianRadiusPlus D ε ≠ sourceHermitianRadiusMinus D ε := by
  have hE : ε • D ≠ 0 := smul_ne_zero hε0.ne' hD0
  intro h
  have hraw : (1 : PairOperator) + ε • D = (1 : PairOperator) - ε • D :=
    (smul_right_injective PairOperator (by norm_num : (1 / 4 : ℝ) ≠ 0)) h
  have hEq : ε • D = -(ε • D) := by
    apply add_left_cancel (a := (1 : PairOperator))
    simpa only [sub_eq_add_neg] using hraw
  have h2 : (2 : ℝ) • (ε • D) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hEq
  exact hE ((smul_eq_zero.mp h2).resolve_left (by norm_num))
end Continuance.SpinReadout
