import Continuance.SpinReadout.RationalProjectionCertificate

/-!
# PUB05: nearest physical matrix for an arbitrary complex input

The Hermitian and skew-Hermitian parts are orthogonal in the Frobenius
metric. Every Hermitian competitor has the same skew-part loss, so its
nearest physical matrix is the projection of the exact Hermitian part.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

theorem source_matrix_frobenius_sq_trace_conj (A : PairOperator) :
    ‖A‖ ^ 2 = (Matrix.trace (A.conjTranspose * A)).re := by
  rw [source_matrix_frobenius_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, RCLike.conj_mul]
  norm_cast

noncomputable def sourceHermitianPart (M : PairOperator) : PairOperator :=
  (1 / 2 : ℝ) • (M + M.conjTranspose)

noncomputable def sourceSkewHermitianPart (M : PairOperator) : PairOperator :=
  (1 / 2 : ℝ) • (M - M.conjTranspose)

theorem source_hermitian_part_isHermitian (M : PairOperator) :
    (sourceHermitianPart M).IsHermitian := by
  simp [sourceHermitianPart, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, add_comm]

theorem source_skew_hermitian_part_conj (M : PairOperator) :
    (sourceSkewHermitianPart M).conjTranspose = -sourceSkewHermitianPart M := by
  simp only [sourceSkewHermitianPart, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, star_trivial]
  rw [show M.conjTranspose - M = -(M - M.conjTranspose) by abel, smul_neg]

theorem source_hermitian_skew_decomposition (M : PairOperator) :
    M = sourceHermitianPart M + sourceSkewHermitianPart M := by
  unfold sourceHermitianPart sourceSkewHermitianPart
  rw [← smul_add]
  rw [show M + M.conjTranspose + (M - M.conjTranspose) = (2 : ℝ) • M by
    rw [two_smul]; abel]
  simp only [smul_smul]
  norm_num

theorem source_hermitian_input_loss_decomposition
    (M Q : PairOperator) (hQ : Q.IsHermitian) :
    ‖Q - M‖ ^ 2 = ‖Q - sourceHermitianPart M‖ ^ 2 + ‖sourceSkewHermitianPart M‖ ^ 2 := by
  let S : PairOperator := Q - sourceHermitianPart M
  let K : PairOperator := sourceSkewHermitianPart M
  have hS : S.conjTranspose = S := (hQ.sub (source_hermitian_part_isHermitian M)).eq
  have hK : K.conjTranspose = -K := source_skew_hermitian_part_conj M
  have he : Q - M = S - K := by
    conv_lhs => rw [source_hermitian_skew_decomposition M]
    dsimp only [S, K]
    abel
  change ‖Q - M‖ ^ 2 = ‖S‖ ^ 2 + ‖K‖ ^ 2
  rw [he, source_matrix_frobenius_sq_trace_conj, source_matrix_frobenius_sq_trace_conj,
    source_matrix_frobenius_sq_trace_conj, Matrix.conjTranspose_sub, hS, hK]
  have hp : (S - -K) * (S - K) = S * S - S * K + K * S - K * K := by noncomm_ring
  rw [hp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_mul_comm K S, neg_mul, Matrix.trace_neg]
  simp [sub_eq_add_neg]

theorem source_arbitrary_input_nearest_theorem (M : PairOperator) :
    let H := sourceHermitianPart M
    let hH := source_hermitian_part_isHermitian M
    (sourceComputedSpectralProjection H hH).PosSemidef ∧
    Matrix.trace (sourceComputedSpectralProjection H hH) = 1 ∧
    ∀ ρ : PairOperator, ρ.PosSemidef → Matrix.trace ρ = 1 →
      ‖sourceComputedSpectralProjection H hH - M‖ ≤ ‖ρ - M‖ := by
  obtain ⟨hp, htr, hnearest⟩ := source_computed_spectral_projection_theorem _
    (source_hermitian_part_isHermitian M)
  refine ⟨hp, htr, ?_⟩
  intro ρ hρ htrρ
  have hn := hnearest ρ hρ htrρ
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  have hopt := source_hermitian_input_loss_decomposition M _ hp.isHermitian
  have hcomp := source_hermitian_input_loss_decomposition M ρ hρ.isHermitian
  have hnopt := norm_nonneg (sourceComputedSpectralProjection _ (source_hermitian_part_isHermitian M) - M)
  have hncomp := norm_nonneg (ρ - M)
  nlinarith

theorem source_spectral_projection_input_congr (A B : PairOperator)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (he : A = B) :
    sourceComputedSpectralProjection A hA = sourceComputedSpectralProjection B hB := by
  cases he
  rfl

end Continuance.SpinReadout
