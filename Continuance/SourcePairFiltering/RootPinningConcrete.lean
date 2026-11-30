import Continuance.SourcePairFiltering.RootProjectorActual
import Continuance.SourcePairFiltering.GraphResolvent
import Continuance.SourcePairFiltering.RootConnectivityProof
import Continuance.SourcePairFiltering.PinningStrict

/-!
# PUB04 concrete shifted graph resolvent

The matrix is assembled from the five source-root Laplacian projectors.
The checked expansion identifies it as the inverse of the actual shifted
graph Laplacian; graph connectivity supplies strict entry positivity.
-/

namespace Continuance.SourcePairFiltering

noncomputable def rootSpectralResolvent (a : ℝ) :
    Matrix (Fin 240) (Fin 240) ℝ :=
  spectralResolvent rootTableProjector rootLaplacianEigenvalue a

theorem root_laplacian_eigenvalue_nonnegative (l : Fin 5) :
    0 ≤ rootLaplacianEigenvalue l := by
  fin_cases l <;> norm_num [rootLaplacianEigenvalue]

theorem root_shifted_spectral_operator (a : ℝ) :
    spectralKernel rootTableProjector
      (fun l => rootLaplacianEigenvalue l + a) =
    (56 + a) • (1 : Matrix (Fin 240) (Fin 240) ℝ) -
      rootAdjacency := by
  have h :
      spectralKernel rootTableProjector
        (fun l => rootLaplacianEigenvalue l + a) =
      rootGraphLaplacian + a • (1 : Matrix (Fin 240) (Fin 240) ℝ) := by
    calc
      spectralKernel rootTableProjector
          (fun l => rootLaplacianEigenvalue l + a) =
        (∑ l : Fin 5, rootLaplacianEigenvalue l • rootTableProjector l) +
          ∑ l : Fin 5, a • rootTableProjector l := by
            simp [spectralKernel, add_smul, Finset.sum_add_distrib]
      _ = rootGraphLaplacian + a • (1 : Matrix (Fin 240) (Fin 240) ℝ) := by
            rw [← root_laplacian_projector_expansion,
              ← Finset.smul_sum, root_table_projector_complete]
  rw [h]
  simp only [rootGraphLaplacian, add_smul]
  abel

theorem root_spectral_resolvent_inverse (a : ℝ) (ha : 0 < a) :
    ((56 + a) • (1 : Matrix (Fin 240) (Fin 240) ℝ) -
      rootAdjacency) * rootSpectralResolvent a = 1 ∧
    rootSpectralResolvent a *
      ((56 + a) • (1 : Matrix (Fin 240) (Fin 240) ℝ) -
        rootAdjacency) = 1 := by
  have hnz (l : Fin 5) : rootLaplacianEigenvalue l + a ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos
      (root_laplacian_eigenvalue_nonnegative l) ha)
  have h := spectral_resolvent_two_sided_inverse rootTableProjector
    root_table_projector_orthogonal root_table_projector_complete
    rootLaplacianEigenvalue a hnz
  simpa [rootSpectralResolvent, root_shifted_spectral_operator] using h

theorem root_spectral_resolvent_entry_positive (a : ℝ) (ha : 0 < a)
    (i j : Fin 240) :
    0 < rootSpectralResolvent a i j := by
  have h := spectral_graph_resolvent_positive rootAdjacency
    root_adjacency_nonnegative (56 : ℝ) a ha root_adjacency_regular
    root_graph_connected rootTableProjector root_table_projector_orthogonal
    root_table_projector_complete rootLaplacianEigenvalue
    root_laplacian_eigenvalue_nonnegative
    (root_shifted_spectral_operator a)
  exact h i j

theorem root_spectral_resolvent_symmetric (a : ℝ) :
    (rootSpectralResolvent a).transpose = rootSpectralResolvent a := by
  simp [rootSpectralResolvent, spectralResolvent, spectralKernel,
    Matrix.transpose_sum, Matrix.transpose_smul,
    root_table_projector_symmetric]

noncomputable def rootPinningNormalizer (a : ℝ) : ℝ :=
  (1 / 240 : ℝ) * ∑ l : Fin 5,
    rootSectorRank l / (rootLaplacianEigenvalue l + a) ^ 2

theorem root_pinning_normalizer_positive (a : ℝ) (ha : 0 < a) :
    0 < rootPinningNormalizer a := by
  unfold rootPinningNormalizer
  apply mul_pos (by norm_num)
  apply Finset.sum_pos'
  · intro l _
    have hs : 0 < rootLaplacianEigenvalue l + a :=
      add_pos_of_nonneg_of_pos (root_laplacian_eigenvalue_nonnegative l) ha
    exact (div_pos (root_sector_rank_positive l) (sq_pos_of_pos hs)).le
  · refine ⟨0, Finset.mem_univ _, ?_⟩
    exact div_pos (root_sector_rank_positive 0)
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos
        (root_laplacian_eigenvalue_nonnegative 0) ha))

theorem root_spectral_resolvent_square_diagonal
    (a : ℝ) (i : Fin 240) :
    (rootSpectralResolvent a * rootSpectralResolvent a) i i =
      rootPinningNormalizer a := by
  simpa [rootSpectralResolvent, rootPinningNormalizer] using
    spectral_resolvent_square_diagonal rootTableProjector
      root_table_projector_orthogonal rootLaplacianEigenvalue
      rootSectorRank root_table_projector_diagonal a i

noncomputable def rootPinningProfile (a : ℝ) :
    Matrix (Fin 240) (Fin 240) ℝ :=
  pinningProfile (rootSpectralResolvent a) (rootPinningNormalizer a)

theorem root_pinning_profile_probability_properties (a : ℝ) (ha : 0 < a) :
    (rootPinningProfile a).transpose = rootPinningProfile a ∧
    (∀ i j, 0 < rootPinningProfile a i j) ∧
    (∀ i, (∑ j, rootPinningProfile a i j) = 1) ∧
    (∀ j, (∑ i, rootPinningProfile a i j) = 1) := by
  exact pinning_profile_probability_properties
    (rootSpectralResolvent a) (rootPinningNormalizer a)
    (root_spectral_resolvent_symmetric a)
    (root_spectral_resolvent_entry_positive a ha)
    (root_pinning_normalizer_positive a ha)
    (root_spectral_resolvent_square_diagonal a)

noncomputable def rootResolventClassValue (a : ℝ) (s : Fin 5) : ℝ :=
  ∑ l : Fin 5,
    (1 / (rootLaplacianEigenvalue l + a)) *
      rootClassCoefficient l s / 240

theorem root_spectral_resolvent_class (a : ℝ) (i j : Fin 240) :
    rootSpectralResolvent a i j =
      rootResolventClassValue a (rootRelation i j) := by
  simp [rootSpectralResolvent, spectralResolvent, spectralKernel,
    rootTableProjector, rootResolventClassValue, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem root_class_dual_orthogonality (s t : Fin 5) :
    (∑ l : Fin 5, rootClassCoefficient l s *
      classInverseWeight rootClassWeight rootSectorRank
        rootClassCoefficient l t) = if s = t then 1 else 0 := by
  fin_cases s <;> fin_cases t <;>
    norm_num [classInverseWeight, rootClassWeight, rootClassPopulation,
      rootSectorRank, rootClassCoefficient, Fin.sum_univ_five]

theorem root_class_dual_reconstruction (values : Fin 5 → ℝ)
    (s : Fin 5) :
    (∑ l : Fin 5, rootClassCoefficient l s *
      (∑ t : Fin 5,
        classInverseWeight rootClassWeight rootSectorRank
          rootClassCoefficient l t * values t)) = values s := by
  calc
    _ = ∑ l : Fin 5, ∑ t : Fin 5,
        rootClassCoefficient l s *
          (classInverseWeight rootClassWeight rootSectorRank
            rootClassCoefficient l t * values t) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum]
    _ = ∑ t : Fin 5, ∑ l : Fin 5,
        rootClassCoefficient l s *
          (classInverseWeight rootClassWeight rootSectorRank
            rootClassCoefficient l t * values t) := Finset.sum_comm
    _ = ∑ t : Fin 5,
        (∑ l : Fin 5, rootClassCoefficient l s *
          classInverseWeight rootClassWeight rootSectorRank
            rootClassCoefficient l t) * values t := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l _
          ring
    _ = values s := by
          simp [root_class_dual_orthogonality]

noncomputable def rootPinningClassValue (a : ℝ) (s : Fin 5) : ℝ :=
  rootResolventClassValue a s ^ 2 / rootPinningNormalizer a

noncomputable def rootPinningFactor (a : ℝ) (l : Fin 5) : ℝ :=
  ∑ s : Fin 5, classInverseWeight rootClassWeight rootSectorRank
    rootClassCoefficient l s * (240 * rootPinningClassValue a s)

theorem root_pinning_profile_class (a : ℝ) (i j : Fin 240) :
    rootPinningProfile a i j =
      rootPinningClassValue a (rootRelation i j) := by
  rw [rootPinningProfile, pinning_profile_source_formula,
    root_spectral_resolvent_class]
  rfl

theorem root_pinning_profile_expansion (a : ℝ) :
    rootPinningProfile a =
      spectralKernel rootTableProjector (rootPinningFactor a) := by
  ext i j
  rw [root_pinning_profile_class]
  simp only [spectralKernel, Matrix.sum_apply, Matrix.smul_apply,
    rootTableProjector, smul_eq_mul]
  have h := root_class_dual_reconstruction
    (fun s => 240 * rootPinningClassValue a s) (rootRelation i j)
  simp only [rootPinningFactor] at h ⊢
  calc
    rootPinningClassValue a (rootRelation i j) =
        (240 * rootPinningClassValue a (rootRelation i j)) / 240 := by ring
    _ = (∑ l : Fin 5,
          rootClassCoefficient l (rootRelation i j) *
            ∑ t : Fin 5,
              classInverseWeight rootClassWeight rootSectorRank
                rootClassCoefficient l t * (240 * rootPinningClassValue a t)) /
            240 := by rw [h]
    _ = ∑ l : Fin 5,
          (∑ t : Fin 5,
            classInverseWeight rootClassWeight rootSectorRank
              rootClassCoefficient l t * (240 * rootPinningClassValue a t)) *
            (rootClassCoefficient l (rootRelation i j) / 240) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro l _
          ring

theorem root_table_projector_posSemidef (l : Fin 5) :
    (rootTableProjector l).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (rootTableProjector l)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    root_table_projector_symmetric, root_table_idempotent] using h

theorem root_laplacian_eigenvalue_le_sixty (l : Fin 5) :
    rootLaplacianEigenvalue l ≤ 60 := by
  fin_cases l <;> norm_num [rootLaplacianEigenvalue]

theorem root_spectral_resolvent_posDef (a : ℝ) (ha : 0 < a) :
    (rootSpectralResolvent a).PosDef := by
  let lower : ℝ := 1 / (60 + a)
  have hlower : 0 < lower := by
    dsimp [lower]
    positivity
  have hcoeff (l : Fin 5) :
      0 ≤ 1 / (rootLaplacianEigenvalue l + a) - lower := by
    have hp : 0 < rootLaplacianEigenvalue l + a :=
      add_pos_of_nonneg_of_pos (root_laplacian_eigenvalue_nonnegative l) ha
    have hu : rootLaplacianEigenvalue l + a ≤ 60 + a :=
      add_le_add_left (root_laplacian_eigenvalue_le_sixty l) a
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp hu)
  have hs :
      (∑ l : Fin 5,
        (1 / (rootLaplacianEigenvalue l + a) - lower) •
          rootTableProjector l).PosSemidef := by
    apply Matrix.posSemidef_sum Finset.univ
    intro l _
    exact (root_table_projector_posSemidef l).smul (hcoeff l)
  have hb : (lower • (1 : Matrix (Fin 240) (Fin 240) ℝ)).PosDef :=
    (Matrix.PosDef.one).smul hlower
  have hsum := hb.add_posSemidef hs
  have heq : rootSpectralResolvent a =
      lower • (1 : Matrix (Fin 240) (Fin 240) ℝ) +
        ∑ l : Fin 5,
          (1 / (rootLaplacianEigenvalue l + a) - lower) •
            rootTableProjector l := by
    unfold rootSpectralResolvent spectralResolvent spectralKernel
    rw [← root_table_projector_complete, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← add_smul]
    congr 1
    ring
  rw [heq]
  exact hsum

theorem root_pinning_profile_posDef (a : ℝ) (ha : 0 < a) :
    (rootPinningProfile a).PosDef := by
  exact pinning_profile_posDef (rootSpectralResolvent a)
    (rootPinningNormalizer a) (root_spectral_resolvent_posDef a ha)
    (root_pinning_normalizer_positive a ha)

theorem root_pinning_zero_factor (a : ℝ) (ha : 0 < a) :
    rootPinningFactor a 0 = 1 := by
  have hrow := (root_pinning_profile_probability_properties a ha).2.2.1
  have h := pinning_zero_sector_factor_one rootTableProjector
    root_table_projector_orthogonal 0
    (by intro i j; simpa using root_table_projector_zero_constant i j)
    (rootPinningFactor a) (rootPinningProfile a)
    (root_pinning_profile_expansion a) hrow (0 : Fin 240)
  exact h

theorem root_pinning_nonzero_factor_bounds
    (a : ℝ) (ha : 0 < a) (l : Fin 5) (hl : l ≠ 0) :
    0 < rootPinningFactor a l ∧ rootPinningFactor a l < 1 := by
  have h := pinning_profile_nonconstant_nonzero_sector_bounds
    (rootSpectralResolvent a) (rootPinningNormalizer a)
    (root_spectral_resolvent_symmetric a)
    (root_spectral_resolvent_entry_positive a ha)
    (root_pinning_normalizer_positive a ha)
    (root_spectral_resolvent_square_diagonal a)
    (root_spectral_resolvent_posDef a ha)
    rootTableProjector root_table_projector_orthogonal
    (rootPinningFactor a)
    (root_pinning_profile_expansion a)
    0 l (Ne.symm hl)
    (by intro i j; simpa using root_table_projector_zero_constant i j)
    (root_table_projector_nonzero l)
  exact h

theorem root_fixed_pinning_preserves_sector_filter
    (a b : ℝ) (response : Fin 5 → ℝ)
    (selected : Fin 5)
    (filter : Matrix (Fin 240) (Fin 240) ℝ → ℝ)
    (filter_extracts : ∀ coefficients : Fin 5 → ℝ,
      filter (spectralKernel rootTableProjector coefficients) =
        coefficients selected) :
    filter (rootPinningProfile a *
      spectralKernel rootTableProjector response *
        rootPinningProfile b) =
      rootPinningFactor a selected * response selected *
        rootPinningFactor b selected := by
  rw [root_pinning_profile_expansion a, root_pinning_profile_expansion b]
  exact fixed_profile_preserves_any_sector_filter
    rootTableProjector root_table_projector_orthogonal
    (rootPinningFactor a) response (rootPinningFactor b)
    selected filter filter_extracts

/-- Trace against a checked spectral projector extracts its coefficient. -/
noncomputable def rootSectorTraceFilter
    (l : Fin 5) (M : Matrix (Fin 240) (Fin 240) ℝ) : ℝ :=
  (∑ i : Fin 240, (rootTableProjector l * M) i i) / rootSectorRank l

theorem root_sector_trace_filter_extracts
    (l : Fin 5) (coefficients : Fin 5 → ℝ) :
    rootSectorTraceFilter l
      (spectralKernel rootTableProjector coefficients) = coefficients l := by
  have hproduct :
      rootTableProjector l * spectralKernel rootTableProjector coefficients =
        coefficients l • rootTableProjector l := by
    unfold spectralKernel
    rw [Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, root_table_projector_orthogonal]
    simp
  unfold rootSectorTraceFilter
  rw [hproduct]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    root_table_projector_trace]
  rw [mul_comm]
  exact mul_div_cancel_left₀ _ (ne_of_gt (root_sector_rank_positive l))

theorem root_trace_filter_pinning_response
    (a b : ℝ) (response : Fin 5 → ℝ) (l : Fin 5) :
    rootSectorTraceFilter l
      (rootPinningProfile a *
        spectralKernel rootTableProjector response *
          rootPinningProfile b) =
      rootPinningFactor a l * response l * rootPinningFactor b l := by
  exact root_fixed_pinning_preserves_sector_filter a b response l
    (rootSectorTraceFilter l) (root_sector_trace_filter_extracts l)

end Continuance.SourcePairFiltering
