import Continuance.SpinReadout.SpectralProjection

/-!
# PUB05: the source four-eigenvalue active-prefix threshold

The input is the descending eigenvalue vector. The last positive prefix
test is evaluated from the fourth entry back to the first, matching the
source's cumulative sums and last-positive-index selection.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

noncomputable def sourceSimplexPrefixThreshold (x : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ((∑ j : Fin 4, if j ≤ k then x j else 0) - 1) / (k.val + 1)

noncomputable def sourceSimplexActiveIndex (x : Fin 4 → ℝ) : Fin 4 :=
  if sourceSimplexPrefixThreshold x 3 < x 3 then 3
  else if sourceSimplexPrefixThreshold x 2 < x 2 then 2
  else if sourceSimplexPrefixThreshold x 1 < x 1 then 1 else 0

noncomputable def sourceSortedSimplexThreshold (x : Fin 4 → ℝ) : ℝ :=
  sourceSimplexPrefixThreshold x (sourceSimplexActiveIndex x)

theorem source_simplex_prefix_values (x : Fin 4 → ℝ) :
    sourceSimplexPrefixThreshold x 0 = x 0 - 1 ∧
    sourceSimplexPrefixThreshold x 1 = (x 0 + x 1 - 1) / 2 ∧
    sourceSimplexPrefixThreshold x 2 = (x 0 + x 1 + x 2 - 1) / 3 ∧
    sourceSimplexPrefixThreshold x 3 = (x 0 + x 1 + x 2 + x 3 - 1) / 4 := by
  norm_num [sourceSimplexPrefixThreshold, Fin.sum_univ_succ, add_assoc]

theorem source_sorted_simplex_normalized
    (x : Fin 4 → ℝ) (h01 : x 1 ≤ x 0) (h12 : x 2 ≤ x 1) (h23 : x 3 ≤ x 2) :
    (∑ i, sourceSimplexClip x (sourceSortedSimplexThreshold x) i) = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := source_simplex_prefix_values x
  by_cases ha3 : sourceSimplexPrefixThreshold x 3 < x 3
  · have hsel : sourceSortedSimplexThreshold x = sourceSimplexPrefixThreshold x 3 := by
      simp [sourceSortedSimplexThreshold, sourceSimplexActiveIndex, ha3]
    rw [hsel]
    have hpos (i : Fin 4) : 0 ≤ x i - sourceSimplexPrefixThreshold x 3 := by
      fin_cases i <;> norm_num at * <;> linarith
    simp only [sourceSimplexClip, max_eq_left (hpos _)]
    norm_num [Fin.sum_univ_succ]
    rw [h3]
    ring
  · by_cases ha2 : sourceSimplexPrefixThreshold x 2 < x 2
    · have hsel : sourceSortedSimplexThreshold x = sourceSimplexPrefixThreshold x 2 := by
        simp [sourceSortedSimplexThreshold, sourceSimplexActiveIndex, ha3, ha2]
      rw [hsel]
      have hp0 : 0 ≤ x 0 - sourceSimplexPrefixThreshold x 2 := by linarith
      have hp1 : 0 ≤ x 1 - sourceSimplexPrefixThreshold x 2 := by linarith
      have hp2 : 0 ≤ x 2 - sourceSimplexPrefixThreshold x 2 := by linarith
      have hp3 : x 3 - sourceSimplexPrefixThreshold x 2 ≤ 0 := by
        rw [h3] at ha3
        rw [h2]
        linarith
      simp [sourceSimplexClip, Fin.sum_univ_succ,
        max_eq_left hp0, max_eq_left hp1, max_eq_left hp2, max_eq_right hp3]
      rw [h2]
      ring
    · by_cases ha1 : sourceSimplexPrefixThreshold x 1 < x 1
      · have hsel : sourceSortedSimplexThreshold x = sourceSimplexPrefixThreshold x 1 := by
          simp [sourceSortedSimplexThreshold, sourceSimplexActiveIndex, ha3, ha2, ha1]
        rw [hsel]
        have hp0 : 0 ≤ x 0 - sourceSimplexPrefixThreshold x 1 := by linarith
        have hp1 : 0 ≤ x 1 - sourceSimplexPrefixThreshold x 1 := by linarith
        have hp2 : x 2 - sourceSimplexPrefixThreshold x 1 ≤ 0 := by
          rw [h2] at ha2
          rw [h1]
          linarith
        have hp3 : x 3 - sourceSimplexPrefixThreshold x 1 ≤ 0 := by linarith
        simp [sourceSimplexClip, Fin.sum_univ_succ,
          max_eq_left hp0, max_eq_left hp1, max_eq_right hp2, max_eq_right hp3]
        rw [h1]
        ring
      · have hsel : sourceSortedSimplexThreshold x = sourceSimplexPrefixThreshold x 0 := by
          simp [sourceSortedSimplexThreshold, sourceSimplexActiveIndex, ha3, ha2, ha1]
        rw [hsel]
        have hp0 : 0 ≤ x 0 - sourceSimplexPrefixThreshold x 0 := by rw [h0]; linarith
        have hp1 : x 1 - sourceSimplexPrefixThreshold x 0 ≤ 0 := by
          rw [h1] at ha1
          rw [h0]
          linarith
        have hp2 : x 2 - sourceSimplexPrefixThreshold x 0 ≤ 0 := by linarith
        have hp3 : x 3 - sourceSimplexPrefixThreshold x 0 ≤ 0 := by linarith
        simp [sourceSimplexClip, Fin.sum_univ_succ,
          max_eq_left hp0, max_eq_right hp1, max_eq_right hp2, max_eq_right hp3]
        rw [h0]
        ring

theorem source_simplex_active_index_last_positive (x : Fin 4 → ℝ) :
    sourceSimplexPrefixThreshold x (sourceSimplexActiveIndex x) <
      x (sourceSimplexActiveIndex x) ∧
    ∀ j : Fin 4, sourceSimplexActiveIndex x < j →
      x j ≤ sourceSimplexPrefixThreshold x j := by
  obtain ⟨h0, _, _, _⟩ := source_simplex_prefix_values x
  by_cases h3 : sourceSimplexPrefixThreshold x 3 < x 3
  · simp only [sourceSimplexActiveIndex, ite_eq_left h3]
    refine ⟨h3, ?_⟩
    intro j hj
    omega
  · by_cases h2 : sourceSimplexPrefixThreshold x 2 < x 2
    · simp only [sourceSimplexActiveIndex, ite_eq_right h3, ite_eq_left h2]
      refine ⟨h2, ?_⟩
      intro j hj
      have hj3 : j = 3 := by omega
      subst j
      linarith
    · by_cases h1 : sourceSimplexPrefixThreshold x 1 < x 1
      · simp only [sourceSimplexActiveIndex, ite_eq_right h3, ite_eq_right h2, ite_eq_left h1]
        refine ⟨h1, ?_⟩
        intro j hj
        have hcases : j = 2 ∨ j = 3 := by omega
        rcases hcases with rfl | rfl <;> linarith
      · simp only [sourceSimplexActiveIndex, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
        refine ⟨by rw [h0]; linarith, ?_⟩
        intro j hj
        have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hcases with rfl | rfl | rfl <;> linarith

theorem source_sorted_simplex_nearest
    (x : Fin 4 → ℝ) (h01 : x 1 ≤ x 0) (h12 : x 2 ≤ x 1) (h23 : x 3 ≤ x 2)
    (q : Fin 4 → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : (∑ i, q i) = 1) :
    (∑ i, (sourceSimplexClip x (sourceSortedSimplexThreshold x) i - x i) ^ 2) ≤
      ∑ i, (q i - x i) ^ 2 := by
  exact source_simplex_clip_nearest x _ (source_sorted_simplex_normalized x h01 h12 h23)
    q hq hs

theorem source_ordered_eigenvalue_threshold_normalized
    (values : PairIndex → ℝ) (e : Fin 4 ≃ PairIndex)
    (h01 : values (e 1) ≤ values (e 0)) (h12 : values (e 2) ≤ values (e 1)) (h23 : values (e 3) ≤ values (e 2)) :
    (∑ i, sourceSimplexClip values (sourceSortedSimplexThreshold (values ∘ e)) i) = 1 := by
  have h := source_sorted_simplex_normalized (values ∘ e) h01 h12 h23
  have he := e.sum_comp (sourceSimplexClip values (sourceSortedSimplexThreshold (values ∘ e)))
  rw [← he]
  exact h

theorem source_ordered_spectral_projection_theorem
    (A : PairOperator) (hA : A.IsHermitian) (e : Fin 4 ≃ PairIndex)
    (h01 : hA.eigenvalues (e 1) ≤ hA.eigenvalues (e 0))
    (h12 : hA.eigenvalues (e 2) ≤ hA.eigenvalues (e 1))
    (h23 : hA.eigenvalues (e 3) ≤ hA.eigenvalues (e 2)) :
    let t := sourceSortedSimplexThreshold (hA.eigenvalues ∘ e)
    (sourceSpectralClip A hA t).PosSemidef ∧
    Matrix.trace (sourceSpectralClip A hA t) = 1 ∧
    ∀ ρ : PairOperator, ρ.PosSemidef → Matrix.trace ρ = 1 →
      ‖sourceSpectralClip A hA t - A‖ ≤ ‖ρ - A‖ := by
  have ht := source_ordered_eigenvalue_threshold_normalized hA.eigenvalues e h01 h12 h23
  have hp := source_spectral_clip_physical A hA _ ht
  refine ⟨hp.1, hp.2, ?_⟩
  intro ρ hρ htr
  exact source_spectral_clip_nearest A hA _ ht ρ hρ htr

end Continuance.SpinReadout
