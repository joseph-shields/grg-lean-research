import Continuance.SpinReadout.ProjectionCertificate

/-!
# PUB05: physical normalization without an exact numerical unitary premise

Nonnegative weights and any finite complex column matrix give a positive
weighted reconstruction. Dividing by its positive real trace gives a
physical matrix even when the supplied numerical columns are not unitary.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

def sourceWeightedReconstruction (U : PairOperator) (p : PairIndex → ℝ) : PairOperator :=
  sourceColumnScaling U p * U.conjTranspose

theorem source_weighted_reconstruction_positive (U : PairOperator) (p : PairIndex → ℝ)
    (hp : ∀ i, 0 ≤ p i) : (sourceWeightedReconstruction U p).PosSemidef := by
  have hd : (sourceRealDiagonal p).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact Complex.nonneg_iff.mpr ⟨hp i, by simp⟩
  rw [sourceWeightedReconstruction, source_column_scaling_eq_diagonal_mul]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same U.conjTranspose

theorem source_hermitian_trace_real (A : PairOperator) (hA : A.IsHermitian) :
    Matrix.trace A = ((Matrix.trace A).re : ℂ) := by
  have h := congrArg Matrix.trace hA.eq
  rw [Matrix.trace_conjTranspose] at h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    linarith

noncomputable def sourceNormalizedWeightedProjection
    (U : PairOperator) (p : PairIndex → ℝ) : PairOperator :=
  (1 / (Matrix.trace (sourceWeightedReconstruction U p)).re : ℝ) •
    sourceWeightedReconstruction U p

theorem source_normalized_weighted_projection_physical
    (U : PairOperator) (p : PairIndex → ℝ) (hp : ∀ i, 0 ≤ p i)
    (htr : 0 < (Matrix.trace (sourceWeightedReconstruction U p)).re) :
    (sourceNormalizedWeightedProjection U p).PosSemidef ∧
      Matrix.trace (sourceNormalizedWeightedProjection U p) = 1 := by
  have hpos := source_weighted_reconstruction_positive U p hp
  constructor
  · exact hpos.smul (le_of_lt (one_div_pos.mpr htr))
  · rw [sourceNormalizedWeightedProjection, Matrix.trace_smul,
      source_hermitian_trace_real _ hpos.isHermitian, Complex.real_smul]
    norm_cast
    exact one_div_mul_cancel (ne_of_gt htr)

theorem source_normalized_weighted_projection_certificate
    (A U : PairOperator) (hA : A.IsHermitian) (p : PairIndex → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (htr : 0 < (Matrix.trace (sourceWeightedReconstruction U p)).re) (t : ℝ)
    (hslack : (sourceProjectionSlack A (sourceNormalizedWeightedProjection U p) t).PosSemidef) :
    ‖sourceNormalizedWeightedProjection U p - sourceComputedSpectralProjection A hA‖ ≤
      Real.sqrt (2 * sourceProjectionDualGap A (sourceNormalizedWeightedProjection U p) t) := by
  obtain ⟨hP, htrace⟩ := source_normalized_weighted_projection_physical U p hp htr
  exact (source_projection_posterior_certificate A _ hA hP htrace t hslack).2.2

end Continuance.SpinReadout
