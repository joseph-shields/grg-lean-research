import Continuance.SpinReadout.HermitianInputProjection

/-!
# Parameterized numerical certificates and exact Hermitian input binding
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

def sourceRationalProjectionChecksAt (c : SourceRationalProjectionCertificate) (ε : ℚ) : Prop :=
  sourceRationalProjectionBaseChecks c ∧ 0 < ε ∧
  sourceRationalProjectionGap c ≤ ε ^ 2 / 8 ∧
  sourceRatSquaredFrobenius (c.rr - c.pr) (c.ri - c.pi) ≤ ε ^ 2 / 4

theorem source_rational_projection_certificate_sound_at
    (c : SourceRationalProjectionCertificate) (ε : ℚ) (hc : sourceRationalProjectionChecksAt c ε) :
    let A := sourceRatComplexMatrix c.ar c.ai
    let hA := source_rational_base_input_hermitian c hc.1
    let P := sourceRatComplexMatrix c.pr c.pi
    let R := sourceRatComplexMatrix c.rr c.ri
    P.PosSemidef ∧ Matrix.trace P = 1 ∧
    ‖R - sourceComputedSpectralProjection A hA‖ ≤ (ε : ℝ) := by
  dsimp only
  obtain ⟨hp, htr⟩ := source_rational_base_candidate_physical c hc.1
  have hz := source_rational_base_slack_positive c hc.1
  have hA := source_rational_base_input_hermitian c hc.1
  have hg := (source_projection_posterior_certificate _ _ hA hp htr _ hz).2.2
  rw [source_rational_projection_gap_cast] at hg
  rcases hc with ⟨_, heps, hgap, herr⟩
  have hepsR : 0 < (ε : ℝ) := (Rat.cast_pos (K := ℝ)).mpr heps
  have hgapR : (sourceRationalProjectionGap c : ℝ) ≤ (ε : ℝ) ^ 2 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hgap
    push_cast at h
    exact h
  have herrR : (sourceRatSquaredFrobenius (c.rr - c.pr) (c.ri - c.pi) : ℝ) ≤
      (ε : ℝ) ^ 2 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).mpr herr
    push_cast at h
    exact h
  have hraw : ‖sourceRatComplexMatrix c.rr c.ri - sourceRatComplexMatrix c.pr c.pi‖ ≤
      (ε : ℝ) / 2 := by
    have hs := source_rat_complex_squared_frobenius (c.rr - c.pr) (c.ri - c.pi)
    rw [source_rat_complex_matrix_sub] at hs
    have hn := norm_nonneg (sourceRatComplexMatrix c.rr c.ri - sourceRatComplexMatrix c.pr c.pi)
    nlinarith
  have hroot : Real.sqrt (2 * (sourceRationalProjectionGap c : ℝ)) ≤ (ε : ℝ) / 2 := by
    have hnonneg := source_projection_dual_gap_nonneg _ _ _ hp htr hz
    rw [source_rational_projection_gap_cast] at hnonneg
    have hs := Real.sq_sqrt (show 0 ≤ 2 * (sourceRationalProjectionGap c : ℝ) by linarith)
    have hn := Real.sqrt_nonneg (2 * (sourceRationalProjectionGap c : ℝ))
    nlinarith
  refine ⟨hp, htr, ?_⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (sourceRatComplexMatrix c.rr c.ri)
    (sourceRatComplexMatrix c.pr c.pi) (sourceComputedSpectralProjection _ hA)
  linarith

def sourceRatHermitianReal (R : SourceRatMatrix) : SourceRatMatrix :=
  (1 / 2 : ℚ) • (R + R.transpose)

def sourceRatHermitianImag (S : SourceRatMatrix) : SourceRatMatrix :=
  (1 / 2 : ℚ) • (S - S.transpose)

theorem source_rat_hermitian_part (R S : SourceRatMatrix) :
    sourceRatComplexMatrix (sourceRatHermitianReal R) (sourceRatHermitianImag S) =
      sourceHermitianPart (sourceRatComplexMatrix R S) := by
  ext i j
  simp [sourceRatHermitianReal, sourceRatHermitianImag, sourceRatComplexMatrix,
    sourceRatMatrixCast, sourceHermitianPart, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Complex.real_smul]
  ring

def sourceRationalToleranceChecks (R S : SourceRatMatrix)
    (c : SourceRationalProjectionCertificate) (ε : ℚ) : Prop :=
  c.ar = sourceRatHermitianReal R ∧ c.ai = sourceRatHermitianImag S ∧
  sourceRatSquaredFrobenius (R - R.transpose) (S + S.transpose) ≤ 1 / 1000000000000000000 ∧
  sourceRationalProjectionChecksAt c ε

theorem source_rational_tolerance_certificate_sound
    (R S : SourceRatMatrix) (c : SourceRationalProjectionCertificate) (ε : ℚ)
    (hc : sourceRationalToleranceChecks R S c ε) :
    let M := sourceRatComplexMatrix R S
    let H := sourceHermitianPart M
    let hH := source_hermitian_part_isHermitian M
    let P := sourceRatComplexMatrix c.pr c.pi
    let O := sourceRatComplexMatrix c.rr c.ri
    P.PosSemidef ∧ Matrix.trace P = 1 ∧
    ‖O - sourceComputedSpectralProjection H hH‖ ≤ (ε : ℝ) := by
  rcases hc with ⟨hr, hi, _, hcert⟩
  have he : sourceRatComplexMatrix c.ar c.ai = sourceHermitianPart (sourceRatComplexMatrix R S) := by
    rw [hr, hi, source_rat_hermitian_part]
  have h := source_rational_projection_certificate_sound_at c ε hcert
  obtain ⟨hp, htr, hbound⟩ := h
  have heproj := source_spectral_projection_input_congr _ _
    (source_rational_base_input_hermitian c hcert.1)
    (source_hermitian_part_isHermitian (sourceRatComplexMatrix R S)) he
  rw [heproj] at hbound
  exact ⟨hp, htr, hbound⟩

theorem source_rational_tolerance_input_bound
    (R S : SourceRatMatrix) (c : SourceRationalProjectionCertificate) (ε : ℚ)
    (hc : sourceRationalToleranceChecks R S c ε) :
    ‖sourceRatComplexMatrix R S - (sourceRatComplexMatrix R S).conjTranspose‖ ≤
      (1 / 1000000000 : ℝ) := by
  have hcheck := hc.2.2.1
  have hR : (sourceRatSquaredFrobenius (R - R.transpose) (S + S.transpose) : ℝ) ≤
      1 / 1000000000000000000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcheck
    norm_num at h ⊢
    exact h
  have hs := source_rat_complex_squared_frobenius (R - R.transpose) (S + S.transpose)
  have he : sourceRatComplexMatrix (R - R.transpose) (S + S.transpose) =
      sourceRatComplexMatrix R S - (sourceRatComplexMatrix R S).conjTranspose := by
    rw [source_rat_complex_matrix_conjTranspose, ← source_rat_complex_matrix_sub, sub_neg_eq_add]
  rw [he] at hs
  have hn := norm_nonneg (sourceRatComplexMatrix R S - (sourceRatComplexMatrix R S).conjTranspose)
  nlinarith

end Continuance.SpinReadout
