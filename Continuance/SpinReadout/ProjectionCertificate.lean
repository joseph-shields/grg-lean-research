import Continuance.SpinReadout.ProjectionSourceArithmetic

/-!
# PUB05: posterior certificate for approximate physical projection

A positive trace-one candidate and positive dual slack give a rigorous
excess-loss certificate independently of the method that produced them.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

theorem source_positive_trace_product (X Y : PairOperator)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (Matrix.trace (X * Y)).re := by
  let U : PairOperator := hY.isHermitian.eigenvectorUnitary
  let L : PairOperator := sourceRealDiagonal hY.isHermitian.eigenvalues
  let B : PairOperator := U.conjTranspose * X * U
  have hB : B.PosSemidef := hX.conjTranspose_mul_mul_same U
  have he : Y = U * L * U.conjTranspose := by
    exact hY.isHermitian.spectral_theorem
  have htrace : Matrix.trace (X * Y) = Matrix.trace (B * L) := by
    rw [he]
    calc
      _ = Matrix.trace ((X * U * L) * U.conjTranspose) := by
        congr 1
        noncomm_ring
      _ = Matrix.trace (U.conjTranspose * (X * U * L)) := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; dsimp only [B]; noncomm_ring
  rw [htrace]
  change 0 ≤ (Matrix.trace (B * Matrix.diagonal
    (fun i => (hY.isHermitian.eigenvalues i : ℂ)))).re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (Complex.nonneg_iff.mp hB.diag_nonneg).1 (hY.eigenvalues_nonneg i))

def sourceProjectionSlack (A P : PairOperator) (t : ℝ) : PairOperator :=
  (t : ℂ) • (1 : PairOperator) - (A - P)

def sourceProjectionDualGap (A P : PairOperator) (t : ℝ) : ℝ :=
  t - (Matrix.trace ((A - P) * P)).re

theorem source_projection_slack_trace (A P ρ : PairOperator) (t : ℝ)
    (htr : Matrix.trace ρ = 1) :
    (Matrix.trace (sourceProjectionSlack A P t * ρ)).re =
      t - (Matrix.trace ((A - P) * ρ)).re := by
  simp [sourceProjectionSlack, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.trace_smul, htr]

theorem source_projection_dual_gap_nonneg
    (A P : PairOperator) (t : ℝ) (hP : P.PosSemidef)
    (htr : Matrix.trace P = 1) (hslack : (sourceProjectionSlack A P t).PosSemidef) :
    0 ≤ sourceProjectionDualGap A P t := by
  have h := source_positive_trace_product _ P hslack hP
  rw [source_projection_slack_trace _ _ _ _ htr] at h
  exact h

theorem source_projection_variational_certificate
    (A P ρ : PairOperator) (t : ℝ) (hρ : ρ.PosSemidef)
    (htrρ : Matrix.trace ρ = 1) (hslack : (sourceProjectionSlack A P t).PosSemidef) :
    (Matrix.trace ((A - P) * (ρ - P))).re ≤ sourceProjectionDualGap A P t := by
  have h := source_positive_trace_product _ ρ hslack hρ
  rw [source_projection_slack_trace _ _ _ _ htrρ] at h
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sourceProjectionDualGap]
  linarith

theorem source_frobenius_loss_difference
    (A P ρ : PairOperator) (hA : A.IsHermitian) (hP : P.IsHermitian) (hρ : ρ.IsHermitian) :
    ‖ρ - A‖ ^ 2 = ‖P - A‖ ^ 2 + ‖ρ - P‖ ^ 2 -
      2 * (Matrix.trace ((A - P) * (ρ - P))).re := by
  rw [source_hermitian_frobenius_sq_trace _ (hρ.sub hA),
    source_hermitian_frobenius_sq_trace _ (hP.sub hA),
    source_hermitian_frobenius_sq_trace _ (hρ.sub hP)]
  have he : Matrix.trace ((ρ - A) * (ρ - A)) =
      Matrix.trace ((P - A) * (P - A)) + Matrix.trace ((ρ - P) * (ρ - P)) -
      2 * Matrix.trace ((A - P) * (ρ - P)) := by
    have hm : (ρ - A) * (ρ - A) =
        (P - A) * (P - A) + (ρ - P) * (ρ - P) -
        (A - P) * (ρ - P) - (ρ - P) * (A - P) := by noncomm_ring
    rw [hm, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_mul_comm (ρ - P) (A - P)]
    ring
  have hr := congrArg Complex.re he
  simpa using hr

theorem source_projection_excess_loss_certificate
    (A P : PairOperator) (hA : A.IsHermitian)
    (hP : P.PosSemidef) (t : ℝ)
    (hslack : (sourceProjectionSlack A P t).PosSemidef)
    (ρ : PairOperator) (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) :
    ‖P - A‖ ^ 2 + ‖ρ - P‖ ^ 2 ≤ ‖ρ - A‖ ^ 2 +
      2 * sourceProjectionDualGap A P t := by
  have hv := source_projection_variational_certificate A P ρ t hρ htrρ hslack
  have he := source_frobenius_loss_difference A P ρ hA hP.isHermitian hρ.isHermitian
  linarith

theorem source_projection_posterior_certificate
    (A P : PairOperator) (hA : A.IsHermitian)
    (hP : P.PosSemidef) (htr : Matrix.trace P = 1) (t : ℝ)
    (hslack : (sourceProjectionSlack A P t).PosSemidef) :
    0 ≤ sourceProjectionDualGap A P t ∧
    (0 ≤ ‖P - A‖ ^ 2 - ‖sourceComputedSpectralProjection A hA - A‖ ^ 2 ∧
      ‖P - A‖ ^ 2 - ‖sourceComputedSpectralProjection A hA - A‖ ^ 2 ≤
        2 * sourceProjectionDualGap A P t) ∧
    ‖P - sourceComputedSpectralProjection A hA‖ ≤
      Real.sqrt (2 * sourceProjectionDualGap A P t) := by
  obtain ⟨hopt, htropt, hnearest⟩ := source_computed_spectral_projection_theorem A hA
  have hgap := source_projection_dual_gap_nonneg A P t hP htr hslack
  have hn := hnearest P hP htr
  have hsq : ‖sourceComputedSpectralProjection A hA - A‖ ^ 2 ≤ ‖P - A‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  have hcert := source_projection_excess_loss_certificate A P hA hP t hslack
    _ hopt htropt
  have hdist : ‖P - sourceComputedSpectralProjection A hA‖ ^ 2 ≤
      2 * sourceProjectionDualGap A P t := by
    rw [norm_sub_rev (sourceComputedSpectralProjection A hA) P] at hcert
    linarith
  refine ⟨hgap, ⟨by linarith, ?_⟩, ?_⟩
  · have hd := sq_nonneg ‖sourceComputedSpectralProjection A hA - P‖
    linarith
  · have hs := Real.sq_sqrt (show 0 ≤ 2 * sourceProjectionDualGap A P t by linarith)
    have hsn := Real.sqrt_nonneg (2 * sourceProjectionDualGap A P t)
    have hdn := norm_nonneg (P - sourceComputedSpectralProjection A hA)
    nlinarith

theorem source_posterior_target_frobenius_allowance
    (A P Q : PairOperator) (hA : A.IsHermitian)
    (hP : P.PosSemidef) (htr : Matrix.trace P = 1) (t : ℝ)
    (hslack : (sourceProjectionSlack A P t).PosSemidef) :
    ‖P - Q‖ ≤ ‖sourceComputedSpectralProjection A hA - Q‖ +
      Real.sqrt (2 * sourceProjectionDualGap A P t) := by
  have h := (source_projection_posterior_certificate A P hA hP htr t hslack).2.2
  have htri := norm_sub_le_norm_sub_add_norm_sub P (sourceComputedSpectralProjection A hA) Q
  linarith

end Continuance.SpinReadout
