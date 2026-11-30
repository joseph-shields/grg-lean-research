import Continuance.SpinReadout.SortedSimplex
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup

/-!
# PUB05: a proved descending eigenvalue-label permutation

Merge sort acts on the four distinct labels, comparing their real values.
Its permutation property preserves labels even when values coincide. The
resulting equivalence supplies the ordering required by the source threshold
algorithm and yields an unconditional nearest physical spectral estimator.
-/

namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

noncomputable def sourceSortedLabels (x : Fin 4 → ℝ) : List (Fin 4) := by
  classical
  exact ([0, 1, 2, 3] : List (Fin 4)).mergeSort (fun i j => decide (x j ≤ x i))

theorem source_sorted_labels_length (x : Fin 4 → ℝ) :
    (sourceSortedLabels x).length = 4 := by
  classical
  simp [sourceSortedLabels]

theorem source_sorted_labels_nodup (x : Fin 4 → ℝ) :
    (sourceSortedLabels x).Nodup := by
  classical
  simp [sourceSortedLabels]

theorem source_sorted_labels_complete (x : Fin 4 → ℝ) (i : Fin 4) :
    i ∈ sourceSortedLabels x := by
  classical
  simp only [sourceSortedLabels, List.mem_mergeSort]
  fin_cases i <;> simp

noncomputable def sourceSortedLabel (x : Fin 4 → ℝ) (i : Fin 4) : Fin 4 :=
  (sourceSortedLabels x).get ⟨i.val, by rw [source_sorted_labels_length]; exact i.isLt⟩

theorem source_sorted_label_bijective (x : Fin 4 → ℝ) :
    Function.Bijective (sourceSortedLabel x) := by
  constructor
  · intro i j hij
    have h := (List.nodup_iff_injective_get.mp (source_sorted_labels_nodup x)) hij
    exact Fin.ext (congrArg (fun k : Fin (sourceSortedLabels x).length => k.val) h)
  · intro j
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (source_sorted_labels_complete x j)
    refine ⟨⟨i.val, by simpa only [source_sorted_labels_length] using i.isLt⟩, ?_⟩
    exact hi

noncomputable def sourceSortingPermutation (x : Fin 4 → ℝ) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (sourceSortedLabel x) (source_sorted_label_bijective x)

theorem source_sorted_labels_descending (x : Fin 4 → ℝ) :
    (sourceSortedLabels x).Pairwise (fun i j => x j ≤ x i) := by
  classical
  have h := List.pairwise_mergeSort
    (le := fun i j : Fin 4 => decide (x j ≤ x i))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at *
      exact le_trans hbc hab)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (x b) (x a))
    ([0, 1, 2, 3] : List (Fin 4))
  simpa only [sourceSortedLabels, decide_eq_true_eq] using h

theorem source_sorting_permutation_descending (x : Fin 4 → ℝ)
    (i j : Fin 4) (hij : i < j) :
    x (sourceSortingPermutation x j) ≤ x (sourceSortingPermutation x i) := by
  exact (source_sorted_labels_descending x).rel_get_of_lt
    (show (⟨i.val, by rw [source_sorted_labels_length]; exact i.isLt⟩ :
      Fin (sourceSortedLabels x).length) <
      ⟨j.val, by rw [source_sorted_labels_length]; exact j.isLt⟩ from hij)

def sourceFourLabelEquiv : Fin 4 ≃ PairIndex :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

noncomputable def sourceEigenvalueSorting (values : PairIndex → ℝ) : Fin 4 ≃ PairIndex :=
  (sourceSortingPermutation (values ∘ sourceFourLabelEquiv)).trans sourceFourLabelEquiv

theorem source_eigenvalue_sorting_descending (values : PairIndex → ℝ)
    (i j : Fin 4) (hij : i < j) :
    values (sourceEigenvalueSorting values j) ≤ values (sourceEigenvalueSorting values i) := by
  exact source_sorting_permutation_descending (values ∘ sourceFourLabelEquiv) i j hij

noncomputable def sourceComputedSpectralThreshold (A : PairOperator) (hA : A.IsHermitian) : ℝ :=
  sourceSortedSimplexThreshold (hA.eigenvalues ∘ sourceEigenvalueSorting hA.eigenvalues)

noncomputable def sourceComputedSpectralProjection (A : PairOperator) (hA : A.IsHermitian) :
    PairOperator := sourceSpectralClip A hA (sourceComputedSpectralThreshold A hA)

theorem source_computed_spectral_projection_theorem (A : PairOperator) (hA : A.IsHermitian) :
    (sourceComputedSpectralProjection A hA).PosSemidef ∧
    Matrix.trace (sourceComputedSpectralProjection A hA) = 1 ∧
    ∀ ρ : PairOperator, ρ.PosSemidef → Matrix.trace ρ = 1 →
      ‖sourceComputedSpectralProjection A hA - A‖ ≤ ‖ρ - A‖ := by
  exact source_ordered_spectral_projection_theorem A hA
    (sourceEigenvalueSorting hA.eigenvalues)
    (source_eigenvalue_sorting_descending _ 0 1 (by decide))
    (source_eigenvalue_sorting_descending _ 1 2 (by decide))
    (source_eigenvalue_sorting_descending _ 2 3 (by decide))

end Continuance.SpinReadout
