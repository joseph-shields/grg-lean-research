import Continuance.SpinReadout.EigenvalueSorting

/-!
# PUB05: exact-arithmetic model of the source projection operations

Cumulative sums, the last positive prefix index, original-order clipping and
column scaling are connected to the proved sorted spectral estimator. This
module models exact reals and an exact spectral decomposition; floating-point
eigensolver/tolerance refinement remains a separate obligation.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

noncomputable def sourceCumulativeEigenvalueShift (x : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (∑ j : Fin 4, if j ≤ k then x j else 0) - 1

theorem source_cumulative_prefix_threshold (x : Fin 4 → ℝ) (k : Fin 4) :
    sourceCumulativeEigenvalueShift x k / (k.val + 1) =
      sourceSimplexPrefixThreshold x k := rfl

noncomputable def sourcePositivePrefixTests (x : Fin 4 → ℝ) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (fun k =>
    0 < x k - sourceCumulativeEigenvalueShift x k / (k.val + 1))

theorem source_positive_prefix_mem_iff (x : Fin 4 → ℝ) (k : Fin 4) :
    k ∈ sourcePositivePrefixTests x ↔ sourceSimplexPrefixThreshold x k < x k := by
  classical
  simp only [sourcePositivePrefixTests, Finset.mem_filter, Finset.mem_univ,
    true_and, source_cumulative_prefix_threshold, sub_pos]

theorem source_positive_prefix_nonempty (x : Fin 4 → ℝ) :
    (sourcePositivePrefixTests x).Nonempty := by
  refine ⟨0, (source_positive_prefix_mem_iff x 0).mpr ?_⟩
  rw [(source_simplex_prefix_values x).1]
  linarith

noncomputable def sourceLastPositivePrefix (x : Fin 4 → ℝ) : Fin 4 :=
  (sourcePositivePrefixTests x).max' (source_positive_prefix_nonempty x)

theorem source_last_positive_prefix_eq_active (x : Fin 4 → ℝ) :
    sourceLastPositivePrefix x = sourceSimplexActiveIndex x := by
  apply (Finset.max'_eq_iff _ _ _).mpr
  obtain ⟨hactive, hlater⟩ := source_simplex_active_index_last_positive x
  refine ⟨(source_positive_prefix_mem_iff x _).mpr hactive, ?_⟩
  intro j hj
  have hpositive := (source_positive_prefix_mem_iff x j).mp hj
  by_contra h
  have hlt : sourceSimplexActiveIndex x < j := lt_of_not_ge h
  have := hlater j hlt
  linarith

noncomputable def sourceExactArithmeticThreshold (x : Fin 4 → ℝ) : ℝ :=
  sourceCumulativeEigenvalueShift x (sourceLastPositivePrefix x) /
    ((sourceLastPositivePrefix x).val + 1)

theorem source_exact_arithmetic_threshold_eq_sorted (x : Fin 4 → ℝ) :
    sourceExactArithmeticThreshold x = sourceSortedSimplexThreshold x := by
  unfold sourceExactArithmeticThreshold
  rw [source_last_positive_prefix_eq_active]
  rfl

theorem source_exact_arithmetic_clipping_normalized
    (x : Fin 4 → ℝ) (h01 : x 1 ≤ x 0) (h12 : x 2 ≤ x 1) (h23 : x 3 ≤ x 2) :
    (∑ i, sourceSimplexClip x (sourceExactArithmeticThreshold x) i) = 1 := by
  rw [source_exact_arithmetic_threshold_eq_sorted]
  exact source_sorted_simplex_normalized x h01 h12 h23

def sourceColumnScaling (U : PairOperator) (p : PairIndex → ℝ) : PairOperator :=
  Matrix.of (fun i j => U i j * (p j : ℂ))

theorem source_column_scaling_eq_diagonal_mul (U : PairOperator) (p : PairIndex → ℝ) :
    sourceColumnScaling U p = U * sourceRealDiagonal p := by
  funext i j
  exact (Matrix.mul_diagonal (fun j => (p j : ℂ)) U i j).symm

noncomputable def sourceExactArithmeticProjection (A : PairOperator) (hA : A.IsHermitian) :
    PairOperator :=
  let x := hA.eigenvalues ∘ sourceEigenvalueSorting hA.eigenvalues
  let t := sourceExactArithmeticThreshold x
  let p := sourceSimplexClip hA.eigenvalues t
  let U : PairOperator := hA.eigenvectorUnitary
  sourceColumnScaling U p * U.conjTranspose

theorem source_exact_arithmetic_projection_eq_computed
    (A : PairOperator) (hA : A.IsHermitian) :
    sourceExactArithmeticProjection A hA = sourceComputedSpectralProjection A hA := by
  dsimp only [sourceExactArithmeticProjection]
  rw [source_exact_arithmetic_threshold_eq_sorted, source_column_scaling_eq_diagonal_mul]
  rfl

theorem source_exact_arithmetic_projection_theorem (A : PairOperator) (hA : A.IsHermitian) :
    (sourceExactArithmeticProjection A hA).PosSemidef ∧
    Matrix.trace (sourceExactArithmeticProjection A hA) = 1 ∧
    ∀ ρ : PairOperator, ρ.PosSemidef → Matrix.trace ρ = 1 →
      ‖sourceExactArithmeticProjection A hA - A‖ ≤ ‖ρ - A‖ := by
  rw [source_exact_arithmetic_projection_eq_computed]
  exact source_computed_spectral_projection_theorem A hA

end Continuance.SpinReadout
