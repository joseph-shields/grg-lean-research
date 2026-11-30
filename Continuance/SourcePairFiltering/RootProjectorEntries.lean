import Continuance.SourcePairFiltering.RootDiagonal
import Continuance.SourcePairFiltering.RootGeometryBridge
import Continuance.SourcePairFiltering.RootClassRegularity

/-!
# PUB04 table matrices on the supplied roots

These matrices have the entries printed in the five-class table. Completeness,
symmetry and diagonal traces are proved here. Their idempotence, pairwise
orthogonality and spectral operator identity are proved downstream in
`RootProjectorActual.lean`.
-/

namespace Continuance.SourcePairFiltering

noncomputable def rootTableProjector (l : Fin 5) : Matrix (Fin 240) (Fin 240) ℝ :=
  fun i j => rootClassCoefficient l (rootRelation i j) / 240

theorem root_class_coefficient_sum (s : Fin 5) :
    (∑ l, rootClassCoefficient l s) = if s = 0 then 240 else 0 := by
  fin_cases s <;>
    norm_num [rootClassCoefficient, Fin.sum_univ_five]

theorem root_table_projector_complete :
    (∑ l, rootTableProjector l) = 1 := by
  ext i j
  calc
    (∑ l, rootTableProjector l) i j =
        (∑ l, rootClassCoefficient l (rootRelation i j)) / 240 := by
          simp only [Matrix.sum_apply, rootTableProjector, Finset.sum_div]
    _ = (if rootRelation i j = 0 then 240 else 0) / 240 := by
          rw [root_class_coefficient_sum]
    _ = (if i = j then 1 else 0 : ℝ) := by
          simp only [root_relation_zero_iff_eq]
          split_ifs <;> norm_num
    _ = (1 : Matrix (Fin 240) (Fin 240) ℝ) i j := by
          simp [Matrix.one_apply]

theorem root_table_projector_symmetric (l : Fin 5) :
    (rootTableProjector l).transpose = rootTableProjector l := by
  ext i j
  simp only [Matrix.transpose_apply, rootTableProjector]
  rw [root_relation_comm]

theorem root_table_projector_zero_constant (i j : Fin 240) :
    rootTableProjector 0 i j = 1 / 240 := by
  have h : ∀ s : Fin 5, rootClassCoefficient 0 s = 1 := by
    intro s
    fin_cases s <;> norm_num [rootClassCoefficient]
  simp [rootTableProjector, h]

theorem root_table_projector_diagonal (l : Fin 5) (i : Fin 240) :
    rootTableProjector l i i = rootSectorRank l / 240 := by
  have hz := (root_relation_zero_iff_eq i i).2 rfl
  rw [rootTableProjector, hz]
  fin_cases l <;> norm_num [rootClassCoefficient, rootSectorRank]

theorem root_table_projector_trace (l : Fin 5) :
    (∑ i, rootTableProjector l i i) = rootSectorRank l := by
  simp only [root_table_projector_diagonal]
  simp
  ring

theorem root_table_projector_nonzero (l : Fin 5) :
    rootTableProjector l ≠ 0 := by
  intro h
  have hd := root_table_projector_diagonal l (0 : Fin 240)
  rw [h] at hd
  simp only [Matrix.zero_apply] at hd
  have hr := root_sector_rank_positive l
  have : (0 : ℝ) < rootSectorRank l / 240 := by positivity
  linarith

theorem root_class_coefficient_population_sum (l : Fin 5) :
    (∑ s, (rootClassPopulation s : ℝ) * rootClassCoefficient l s) =
      if l = 0 then 240 else 0 := by
  fin_cases l <;>
    norm_num [rootClassPopulation, rootClassCoefficient, Fin.sum_univ_five]

theorem root_table_projector_row_sum (l : Fin 5) (i : Fin 240) :
    (∑ j, rootTableProjector l i j) = if l = 0 then 1 else 0 := by
  have fiber (s : Fin 5) :
      (∑ j ∈ Finset.univ with rootRelation i j = s,
        rootTableProjector l i j) =
        (rootClassPopulation s : ℝ) * rootClassCoefficient l s / 240 := by
    have entry (j : Fin 240)
        (hj : j ∈ Finset.univ.filter (fun j => rootRelation i j = s)) :
        rootTableProjector l i j = rootClassCoefficient l s / 240 := by
      simp [rootTableProjector, (Finset.mem_filter.mp hj).2]
    simp_rw [Finset.sum_congr rfl entry]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [root_all_row_populations]
    ring
  calc
    (∑ j, rootTableProjector l i j) =
        ∑ s, ∑ j ∈ Finset.univ with rootRelation i j = s,
          rootTableProjector l i j := by
            symm
            exact Finset.sum_fiberwise Finset.univ (rootRelation i)
              (fun j => rootTableProjector l i j)
    _ = ∑ s, (rootClassPopulation s : ℝ) * rootClassCoefficient l s / 240 := by
          simp_rw [fiber]
    _ = (∑ s, (rootClassPopulation s : ℝ) * rootClassCoefficient l s) / 240 := by
          rw [Finset.sum_div]
    _ = if l = 0 then 1 else 0 := by
          rw [root_class_coefficient_population_sum]
          split_ifs <;> norm_num

theorem root_table_projector_column_sum (l : Fin 5) (j : Fin 240) :
    (∑ i, rootTableProjector l i j) = if l = 0 then 1 else 0 := by
  calc
    (∑ i, rootTableProjector l i j) =
        ∑ i, rootTableProjector l j i := by
          apply Finset.sum_congr rfl
          intro i _
          unfold rootTableProjector
          rw [root_relation_comm]
    _ = if l = 0 then 1 else 0 := root_table_projector_row_sum l j

theorem root_table_zero_mul (l : Fin 5) :
    rootTableProjector 0 * rootTableProjector l =
      if l = 0 then rootTableProjector 0 else 0 := by
  ext i j
  calc
    (rootTableProjector 0 * rootTableProjector l) i j =
        ∑ k, (1 / 240 : ℝ) * rootTableProjector l k j := by
          simp [Matrix.mul_apply, root_table_projector_zero_constant]
    _ = (1 / 240 : ℝ) * ∑ k, rootTableProjector l k j := by
          rw [Finset.mul_sum]
    _ = (if l = 0 then rootTableProjector 0 else 0) i j := by
          rw [root_table_projector_column_sum]
          by_cases h : l = 0
          · subst l
            simp [root_table_projector_zero_constant]
          · simp [h]

theorem root_table_mul_zero (l : Fin 5) :
    rootTableProjector l * rootTableProjector 0 =
      if l = 0 then rootTableProjector 0 else 0 := by
  ext i j
  calc
    (rootTableProjector l * rootTableProjector 0) i j =
        ∑ k, rootTableProjector l i k * (1 / 240 : ℝ) := by
          simp [Matrix.mul_apply, root_table_projector_zero_constant]
    _ = (∑ k, rootTableProjector l i k) * (1 / 240 : ℝ) := by
          rw [Finset.sum_mul]
    _ = (if l = 0 then rootTableProjector 0 else 0) i j := by
          rw [root_table_projector_row_sum]
          by_cases h : l = 0
          · subst l
            simp [root_table_projector_zero_constant]
          · simp [h]

end Continuance.SourcePairFiltering
