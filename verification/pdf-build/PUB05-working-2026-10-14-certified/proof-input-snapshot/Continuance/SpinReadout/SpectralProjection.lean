import Continuance.SpinReadout.SimplexProjection

/-!
# PUB05: spectral simplex projection gives a nearest physical matrix

All norms in this module are Mathlib's matrix Frobenius norms. The simplex
threshold theorem is lifted through the actual Hermitian spectral theorem.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

theorem source_matrix_frobenius_sq (A : PairOperator) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg _)))

theorem source_hermitian_frobenius_sq_trace (A : PairOperator) (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = (Matrix.trace (A * A)).re := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self A
  rw [hA.eq] at hp
  have hn : 0 ≤ (Matrix.trace (A * A)).re :=
    (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [hermitian_frobenius_norm_eq_sqrt_trace A hA]
  exact Real.sq_sqrt hn

theorem source_unitary_conjugate_hermitian
    (U A : PairOperator) (hA : A.IsHermitian) :
    (U.conjTranspose * A * U).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

theorem source_unitary_conjugate_frobenius_sq
    (U A : PairOperator) (hUU : U * U.conjTranspose = 1) (hA : A.IsHermitian) :
    ‖U.conjTranspose * A * U‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [source_hermitian_frobenius_sq_trace _ (source_unitary_conjugate_hermitian U A hA),
    source_hermitian_frobenius_sq_trace _ hA]
  have he : (U.conjTranspose * A * U) * (U.conjTranspose * A * U) =
      U.conjTranspose * (A * A) * U := by
    calc
      _ = U.conjTranspose * A * (U * U.conjTranspose) * A * U := by noncomm_ring
      _ = _ := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [he, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

def sourceRealDiagonal (v : PairIndex → ℝ) : PairOperator :=
  Matrix.diagonal (fun i => (v i : ℂ))

theorem source_real_diagonal_hermitian (v : PairIndex → ℝ) :
    (sourceRealDiagonal v).IsHermitian := by
  simp [sourceRealDiagonal, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]

theorem source_real_diagonal_distance_sq (v w : PairIndex → ℝ) :
    ‖sourceRealDiagonal v - sourceRealDiagonal w‖ ^ 2 =
      ∑ i, (v i - w i) ^ 2 := by
  unfold sourceRealDiagonal
  rw [Matrix.diagonal_sub]
  rw [source_matrix_frobenius_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [← Complex.ofReal_sub, Complex.norm_real, sq_abs]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem source_diagonal_distance_lower_bound (A : PairOperator) (v : PairIndex → ℝ) :
    (∑ i, ((A i i).re - v i) ^ 2) ≤ ‖A - sourceRealDiagonal v‖ ^ 2 := by
  rw [source_matrix_frobenius_sq]
  apply Finset.sum_le_sum
  intro i _
  have hn := Complex.abs_re_le_norm ((A - sourceRealDiagonal v) i i)
  have hr : ((A - sourceRealDiagonal v) i i).re = (A i i).re - v i := by
    simp [sourceRealDiagonal]
  rw [hr] at hn
  have hs : ((A i i).re - v i) ^ 2 ≤ ‖(A - sourceRealDiagonal v) i i‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg ((A i i).re - v i))
      (norm_nonneg ((A - sourceRealDiagonal v) i i))).mpr hn
    simpa only [sq_abs] using h
  exact hs.trans (Finset.single_le_sum (fun j _ =>
    sq_nonneg (‖(A - sourceRealDiagonal v) i j‖)) (Finset.mem_univ i))

noncomputable def sourceSpectralClip (A : PairOperator) (hA : A.IsHermitian) (t : ℝ) :
    PairOperator :=
  let U : PairOperator := hA.eigenvectorUnitary
  U * sourceRealDiagonal (sourceSimplexClip hA.eigenvalues t) * U.conjTranspose

theorem source_spectral_clip_physical
    (A : PairOperator) (hA : A.IsHermitian) (t : ℝ)
    (ht : (∑ i, sourceSimplexClip hA.eigenvalues t i) = 1) :
    (sourceSpectralClip A hA t).PosSemidef ∧
      Matrix.trace (sourceSpectralClip A hA t) = 1 := by
  let U : PairOperator := hA.eigenvectorUnitary
  let p := sourceSimplexClip hA.eigenvalues t
  have hU : U.conjTranspose * U = 1 := by
    change star U * U = 1
    simp [U]
  have hp : (sourceRealDiagonal p).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    exact Complex.nonneg_iff.mpr ⟨source_simplex_clip_nonneg _ _ i, by simp⟩
  change (U * sourceRealDiagonal p * U.conjTranspose).PosSemidef ∧
    Matrix.trace (U * sourceRealDiagonal p * U.conjTranspose) = 1
  constructor
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      hp.conjTranspose_mul_mul_same U.conjTranspose
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    simpa [sourceRealDiagonal, Matrix.trace, Matrix.diag_apply, ← Complex.ofReal_sum] using
      congrArg (fun x : ℝ => (x : ℂ)) ht

theorem source_spectral_clip_nearest
    (A : PairOperator) (hA : A.IsHermitian) (t : ℝ)
    (ht : (∑ i, sourceSimplexClip hA.eigenvalues t i) = 1)
    (ρ : PairOperator) (hρ : ρ.PosSemidef) (htr : Matrix.trace ρ = 1) :
    ‖sourceSpectralClip A hA t - A‖ ≤ ‖ρ - A‖ := by
  let U : PairOperator := hA.eigenvectorUnitary
  let p := sourceSimplexClip hA.eigenvalues t
  let P : PairOperator := sourceSpectralClip A hA t
  let Q : PairOperator := U.conjTranspose * ρ * U
  have hU : U.conjTranspose * U = 1 := by
    change star U * U = 1
    simp [U]
  have hUU : U * U.conjTranspose = 1 := by
    change U * star U = 1
    simp [U]
  have hp := source_spectral_clip_physical A hA t ht
  have hQ : Q.PosSemidef := hρ.conjTranspose_mul_mul_same U
  have htrQ : Matrix.trace Q = 1 := by
    dsimp [Q]
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, htr]
  have hq (i : PairIndex) : 0 ≤ (Q i i).re :=
    (Complex.nonneg_iff.mp hQ.diag_nonneg).1
  have hsumq : (∑ i, (Q i i).re) = 1 := by
    have hr := congrArg Complex.re htrQ
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hr
  have hdiagA : U.conjTranspose * A * U = sourceRealDiagonal hA.eigenvalues := by
    conv_lhs => rw [hA.spectral_theorem]
    change U.conjTranspose * (U * sourceRealDiagonal hA.eigenvalues * U.conjTranspose) * U = _
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have hdiagP : U.conjTranspose * P * U = sourceRealDiagonal p := by
    change U.conjTranspose * (U * sourceRealDiagonal p * U.conjTranspose) * U = _
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  have heP : U.conjTranspose * (P - A) * U =
      sourceRealDiagonal p - sourceRealDiagonal hA.eigenvalues := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiagP, hdiagA]
  have heρ : U.conjTranspose * (ρ - A) * U =
      Q - sourceRealDiagonal hA.eigenvalues := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiagA]
  have hnormP := source_unitary_conjugate_frobenius_sq U (P - A) hUU
    (hp.1.isHermitian.sub hA)
  have hnormρ := source_unitary_conjugate_frobenius_sq U (ρ - A) hUU
    (hρ.isHermitian.sub hA)
  rw [heP] at hnormP
  rw [heρ] at hnormρ
  have hsquares : ‖P - A‖ ^ 2 ≤ ‖ρ - A‖ ^ 2 := by
    calc
      _ = ∑ i, (p i - hA.eigenvalues i) ^ 2 := by
        rw [← hnormP, source_real_diagonal_distance_sq]
      _ ≤ ∑ i, ((Q i i).re - hA.eigenvalues i) ^ 2 :=
        source_simplex_clip_nearest _ t ht _ hq hsumq
      _ ≤ ‖Q - sourceRealDiagonal hA.eigenvalues‖ ^ 2 :=
        source_diagonal_distance_lower_bound Q hA.eigenvalues
      _ = _ := hnormρ
  have hnP := norm_nonneg (P - A)
  have hnρ := norm_nonneg (ρ - A)
  change ‖P - A‖ ≤ ‖ρ - A‖
  nlinarith

theorem source_spectral_projection_exists (A : PairOperator) (hA : A.IsHermitian) :
    ∃ t : ℝ,
      (∑ i, sourceSimplexClip hA.eigenvalues t i) = 1 ∧
      (sourceSpectralClip A hA t).PosSemidef ∧
      Matrix.trace (sourceSpectralClip A hA t) = 1 ∧
      ∀ ρ : PairOperator, ρ.PosSemidef → Matrix.trace ρ = 1 →
        ‖sourceSpectralClip A hA t - A‖ ≤ ‖ρ - A‖ := by
  obtain ⟨t, ht⟩ := source_simplex_threshold_exists hA.eigenvalues
  obtain ⟨hp, htr⟩ := source_spectral_clip_physical A hA t ht
  exact ⟨t, ht, hp, htr, fun ρ hρ htrρ => source_spectral_clip_nearest A hA t ht ρ hρ htrρ⟩

end Continuance.SpinReadout
