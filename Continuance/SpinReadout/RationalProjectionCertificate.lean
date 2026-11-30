import Continuance.SpinReadout.RationalComplexMatrix

/-!
# PUB05: a rational certificate checker with a complex-matrix soundness proof

The checks use exact rational identities, nonnegative factor weights, trace,
dual gap and stored-output error. No numerical eigensolver fact is a premise
of the soundness theorem.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

structure SourceRationalProjectionCertificate where
  ar : SourceRatMatrix
  ai : SourceRatMatrix
  pr : SourceRatMatrix
  pi : SourceRatMatrix
  rr : SourceRatMatrix
  ri : SourceRatMatrix
  plr : SourceRatMatrix
  pli : SourceRatMatrix
  pd : PairIndex → ℚ
  zlr : SourceRatMatrix
  zli : SourceRatMatrix
  zd : PairIndex → ℚ
  t : ℚ

def sourceRationalProjectionGap (c : SourceRationalProjectionCertificate) : ℚ :=
  c.t - Matrix.trace ((c.ar - c.pr) * c.pr - (c.ai - c.pi) * c.pi)

def sourceRatSquaredFrobenius (R S : SourceRatMatrix) : ℚ :=
  ∑ i, ∑ j, ((R i j) ^ 2 + (S i j) ^ 2)

def sourceRationalProjectionBaseChecks (c : SourceRationalProjectionCertificate) : Prop :=
  c.ar.transpose = c.ar ∧ c.ai.transpose = -c.ai ∧
  (∀ i, 0 ≤ c.pd i) ∧ (∀ i, 0 ≤ c.zd i) ∧
  c.pr = sourceRatFactorReal c.plr c.pli c.pd ∧
  c.pi = sourceRatFactorImag c.plr c.pli c.pd ∧
  Matrix.trace c.pr = 1 ∧ Matrix.trace c.pi = 0 ∧
  c.t • (1 : SourceRatMatrix) - (c.ar - c.pr) = sourceRatFactorReal c.zlr c.zli c.zd ∧
  -(c.ai - c.pi) = sourceRatFactorImag c.zlr c.zli c.zd

def sourceRationalProjectionChecks (c : SourceRationalProjectionCertificate) : Prop :=
  sourceRationalProjectionBaseChecks c ∧
  sourceRationalProjectionGap c ≤ 1 / 8000000000000 ∧
  sourceRatSquaredFrobenius (c.rr - c.pr) (c.ri - c.pi) ≤ 1 / 4000000000000

theorem source_rat_complex_squared_frobenius (R S : SourceRatMatrix) :
    ‖sourceRatComplexMatrix R S‖ ^ 2 = (sourceRatSquaredFrobenius R S : ℝ) := by
  rw [source_matrix_frobenius_sq]
  unfold sourceRatSquaredFrobenius
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_norm_sq]
  simp [sourceRatComplexMatrix, sourceRatMatrixCast, Complex.normSq, Complex.mul_re, Complex.mul_im, sq]

theorem source_rational_base_input_hermitian
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionBaseChecks c) :
    (sourceRatComplexMatrix c.ar c.ai).IsHermitian := by
  rcases hc with ⟨hr, hi, _⟩
  change (sourceRatComplexMatrix c.ar c.ai).conjTranspose = _
  rw [source_rat_complex_matrix_conjTranspose, hr, hi, neg_neg]

theorem source_rational_base_candidate_physical
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionBaseChecks c) :
    (sourceRatComplexMatrix c.pr c.pi).PosSemidef ∧
    Matrix.trace (sourceRatComplexMatrix c.pr c.pi) = 1 := by
  rcases hc with ⟨_, _, hp, _, hpr, hpi, htr, hti, _⟩
  constructor
  · rw [hpr, hpi]
    exact source_rat_complex_factor_positive _ _ _ hp
  · rw [source_rat_complex_matrix_trace, htr, hti]
    norm_num

theorem source_rational_base_slack_positive
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionBaseChecks c) :
    (sourceProjectionSlack (sourceRatComplexMatrix c.ar c.ai)
      (sourceRatComplexMatrix c.pr c.pi) (c.t : ℝ)).PosSemidef := by
  rcases hc with ⟨_, _, _, hz, _, _, _, _, hzr, hzi⟩
  have he := source_rat_complex_matrix_sub (c.t • (1 : SourceRatMatrix)) 0
    (c.ar - c.pr) (c.ai - c.pi)
  rw [zero_sub, source_rat_complex_scalar_identity,
    source_rat_complex_matrix_sub] at he
  have ht : ((c.t : ℝ) : ℂ) = (c.t : ℂ) := by norm_cast
  unfold sourceProjectionSlack
  rw [ht, ← he, hzr, hzi]
  exact source_rat_complex_factor_positive _ _ _ hz

theorem source_rational_projection_gap_cast (c : SourceRationalProjectionCertificate) :
    sourceProjectionDualGap (sourceRatComplexMatrix c.ar c.ai)
      (sourceRatComplexMatrix c.pr c.pi) (c.t : ℝ) = (sourceRationalProjectionGap c : ℝ) := by
  rw [sourceProjectionDualGap, ← source_rat_complex_matrix_sub,
    source_rat_complex_matrix_mul, source_rat_complex_matrix_trace_re]
  unfold sourceRationalProjectionGap
  push_cast
  rfl

theorem source_rational_certificate_input_hermitian
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionChecks c) :
    (sourceRatComplexMatrix c.ar c.ai).IsHermitian :=
  source_rational_base_input_hermitian c hc.1

theorem source_rational_certificate_candidate_physical
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionChecks c) :
    (sourceRatComplexMatrix c.pr c.pi).PosSemidef ∧
    Matrix.trace (sourceRatComplexMatrix c.pr c.pi) = 1 :=
  source_rational_base_candidate_physical c hc.1

theorem source_rational_certificate_slack_positive
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionChecks c) :
    (sourceProjectionSlack (sourceRatComplexMatrix c.ar c.ai)
      (sourceRatComplexMatrix c.pr c.pi) (c.t : ℝ)).PosSemidef :=
  source_rational_base_slack_positive c hc.1

theorem source_rational_projection_certificate_sound
    (c : SourceRationalProjectionCertificate) (hc : sourceRationalProjectionChecks c) :
    let A := sourceRatComplexMatrix c.ar c.ai
    let hA := source_rational_certificate_input_hermitian c hc
    let P := sourceRatComplexMatrix c.pr c.pi
    let R := sourceRatComplexMatrix c.rr c.ri
    P.PosSemidef ∧ Matrix.trace P = 1 ∧
    ‖R - sourceComputedSpectralProjection A hA‖ ≤ (1 / 1000000 : ℝ) := by
  dsimp only
  obtain ⟨hp, htr⟩ := source_rational_certificate_candidate_physical c hc
  have hz := source_rational_certificate_slack_positive c hc
  have hA := source_rational_certificate_input_hermitian c hc
  have hg := (source_projection_posterior_certificate _ _ hA hp htr _ hz).2.2
  rw [source_rational_projection_gap_cast] at hg
  rcases hc with ⟨_, hgap, herr⟩
  have hgapR : (sourceRationalProjectionGap c : ℝ) ≤ 1 / 8000000000000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hgap
    norm_num at h ⊢
    exact h
  have herrR : (sourceRatSquaredFrobenius (c.rr - c.pr) (c.ri - c.pi) : ℝ) ≤
      1 / 4000000000000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr herr
    norm_num at h ⊢
    exact h
  have hraw : ‖sourceRatComplexMatrix c.rr c.ri - sourceRatComplexMatrix c.pr c.pi‖ ≤
      (1 / 2000000 : ℝ) := by
    have hs := source_rat_complex_squared_frobenius (c.rr - c.pr) (c.ri - c.pi)
    rw [source_rat_complex_matrix_sub] at hs
    have hn := norm_nonneg (sourceRatComplexMatrix c.rr c.ri - sourceRatComplexMatrix c.pr c.pi)
    nlinarith
  have hroot : Real.sqrt (2 * (sourceRationalProjectionGap c : ℝ)) ≤ (1 / 2000000 : ℝ) := by
    have hnonneg := source_projection_dual_gap_nonneg _ _ _ hp htr hz
    rw [source_rational_projection_gap_cast] at hnonneg
    have hs := Real.sq_sqrt (show 0 ≤ 2 * (sourceRationalProjectionGap c : ℝ) by linarith)
    have hn := Real.sqrt_nonneg (2 * (sourceRationalProjectionGap c : ℝ))
    nlinarith
  refine ⟨hp, htr, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (sourceRatComplexMatrix c.rr c.ri)
    (sourceRatComplexMatrix c.pr c.pi) (sourceComputedSpectralProjection _ hA)
  linarith

end Continuance.SpinReadout
