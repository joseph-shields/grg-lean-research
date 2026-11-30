import Continuance.SourcePairFiltering.FinitePinning
import Mathlib.Tactic

/-!
# Finite graph resolvent maximum principle

This module works with a finite weighted adjacency matrix. It does not
identify the weights with the specified 240-root graph; that binding is
proved downstream in `RootPinningConcrete.lean`.
-/

namespace Continuance.SourcePairFiltering

variable {label : Type*} [Fintype label] [Nonempty label]

/-- A strictly shifted finite graph Laplacian maps a nonnegative
right-hand side to a nonnegative solution. -/
theorem shifted_laplacian_solution_nonnegative
    (adjacency : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (shift_positive : 0 < shift)
    (row_sum : ∀ i, (∑ j, adjacency i j) = degree)
    (solution source : label → ℝ)
    (source_nonnegative : ∀ i, 0 ≤ source i)
    (equation : ∀ i,
      (degree + shift) * solution i -
        ∑ j, adjacency i j * solution j = source i) :
    ∀ i, 0 ≤ solution i := by
  obtain ⟨minimum, _, minimum_lower⟩ :=
    (Finset.univ : Finset label).exists_min_image solution
      Finset.univ_nonempty
  have lower (j : label) : solution minimum ≤ solution j :=
    minimum_lower j (Finset.mem_univ j)
  have weighted_lower :
      degree * solution minimum ≤
        ∑ j, adjacency minimum j * solution j := by
    calc
      degree * solution minimum =
          ∑ j, adjacency minimum j * solution minimum := by
            rw [← Finset.sum_mul, row_sum]
      _ ≤ ∑ j, adjacency minimum j * solution j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (lower j)
          (adjacency_nonnegative minimum j)
  have minimum_nonnegative : 0 ≤ solution minimum := by
    by_contra h
    have minimum_negative : solution minimum < 0 := lt_of_not_ge h
    have shifted_negative : shift * solution minimum < 0 :=
      mul_neg_of_pos_of_neg shift_positive minimum_negative
    have hsource := source_nonnegative minimum
    have hequation := equation minimum
    nlinarith
  intro i
  exact minimum_nonnegative.trans (lower i)

/-- Every column of a two-sided resolvent of a strictly shifted
nonnegative regular adjacency matrix is nonnegative. -/
theorem shifted_graph_resolvent_nonnegative [DecidableEq label]
    (adjacency resolvent : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (shift_positive : 0 < shift)
    (row_sum : ∀ i, (∑ j, adjacency i j) = degree)
    (inverse : ((degree + shift) • (1 : Matrix label label ℝ) -
        adjacency) * resolvent = 1) :
    ∀ i j, 0 ≤ resolvent i j := by
  have hmatrix :
      (degree + shift) • resolvent - adjacency * resolvent = 1 := by
    simpa [sub_mul, Matrix.smul_mul] using inverse
  intro i j
  have equation (k : label) :
      (degree + shift) * resolvent k j -
        ∑ t, adjacency k t * resolvent t j =
          if k = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix label label ℝ => M k j) hmatrix
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have source_nonnegative (k : label) :
      0 ≤ (if k = j then (1 : ℝ) else 0) := by
    split <;> norm_num
  exact shifted_laplacian_solution_nonnegative adjacency
    adjacency_nonnegative degree shift shift_positive row_sum
    (fun k => resolvent k j) (fun k => if k = j then 1 else 0)
    source_nonnegative equation i

omit [Nonempty label] in
/-- A nonnegative solution is positive wherever its forcing is positive. -/
theorem shifted_laplacian_solution_positive_at_source
    (adjacency : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (solution source : label → ℝ)
    (solution_nonnegative : ∀ i, 0 ≤ solution i)
    (equation : ∀ i,
      (degree + shift) * solution i -
        ∑ j, adjacency i j * solution j = source i)
    (i : label) (source_positive : 0 < source i) :
    0 < solution i := by
  by_contra h
  have solution_zero : solution i = 0 :=
    le_antisymm (le_of_not_gt h) (solution_nonnegative i)
  have weighted_nonnegative :
      0 ≤ ∑ j, adjacency i j * solution j := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (adjacency_nonnegative i j)
      (solution_nonnegative j)
  have hequation := equation i
  rw [solution_zero] at hequation
  nlinarith

omit [Nonempty label] in
/-- Positivity propagates backward across every positive adjacency
entry of a nonnegative graph resolvent column. -/
theorem shifted_laplacian_solution_positive_at_neighbor
    (adjacency : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (solution source : label → ℝ)
    (solution_nonnegative : ∀ i, 0 ≤ solution i)
    (source_nonnegative : ∀ i, 0 ≤ source i)
    (equation : ∀ i,
      (degree + shift) * solution i -
        ∑ j, adjacency i j * solution j = source i)
    (i k : label) (edge : 0 < adjacency i k)
    (neighbor_positive : 0 < solution k) :
    0 < solution i := by
  have weighted_positive :
      0 < ∑ j, adjacency i j * solution j := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (adjacency_nonnegative i j)
        (solution_nonnegative j)
    · exact ⟨k, Finset.mem_univ k,
        mul_pos edge neighbor_positive⟩
  by_contra h
  have solution_zero : solution i = 0 :=
    le_antisymm (le_of_not_gt h) (solution_nonnegative i)
  have hequation := equation i
  rw [solution_zero] at hequation
  nlinarith [source_nonnegative i]

omit [Nonempty label] in
/-- Positive forcing reaches every vertex connected by positive
adjacency entries in the equation's propagation direction. -/
theorem shifted_laplacian_solution_positive_on_reachable
    (adjacency : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (solution source : label → ℝ)
    (solution_nonnegative : ∀ i, 0 ≤ solution i)
    (source_nonnegative : ∀ i, 0 ≤ source i)
    (equation : ∀ i,
      (degree + shift) * solution i -
        ∑ j, adjacency i j * solution j = source i)
    (origin target : label) (origin_positive : 0 < source origin)
    (path : Relation.ReflTransGen
      (fun earlier later => 0 < adjacency later earlier) origin target) :
    0 < solution target := by
  induction path with
  | refl =>
      exact shifted_laplacian_solution_positive_at_source adjacency
        adjacency_nonnegative degree shift solution source
        solution_nonnegative equation origin origin_positive
  | @tail previous next _ edge ih =>
      exact shifted_laplacian_solution_positive_at_neighbor adjacency
        adjacency_nonnegative degree shift solution source
        solution_nonnegative source_nonnegative equation
        next previous edge ih

/-- A connected finite regular nonnegative adjacency matrix has a
strictly positive shifted resolvent, once the stated inverse identity
is established. The path uses positive directed entries; symmetry of
an undirected graph is a sufficient way to supply it. -/
theorem shifted_graph_resolvent_positive [DecidableEq label]
    (adjacency resolvent : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (shift_positive : 0 < shift)
    (row_sum : ∀ i, (∑ j, adjacency i j) = degree)
    (connected : ∀ origin target,
      Relation.ReflTransGen
        (fun earlier later => 0 < adjacency later earlier)
        origin target)
    (inverse : ((degree + shift) • (1 : Matrix label label ℝ) -
        adjacency) * resolvent = 1) :
    ∀ i j, 0 < resolvent i j := by
  have nonnegative := shifted_graph_resolvent_nonnegative adjacency
    resolvent adjacency_nonnegative degree shift shift_positive
    row_sum inverse
  have hmatrix :
      (degree + shift) • resolvent - adjacency * resolvent = 1 := by
    simpa [sub_mul, Matrix.smul_mul] using inverse
  intro i j
  have equation (k : label) :
      (degree + shift) * resolvent k j -
        ∑ t, adjacency k t * resolvent t j =
          if k = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix label label ℝ => M k j) hmatrix
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have source_nonnegative (k : label) :
      0 ≤ (if k = j then (1 : ℝ) else 0) := by
    split <;> norm_num
  have source_positive :
      0 < (if j = j then (1 : ℝ) else 0) := by simp
  exact shifted_laplacian_solution_positive_on_reachable
    adjacency adjacency_nonnegative degree shift
    (fun k => resolvent k j) (fun k => if k = j then 1 else 0)
    (fun k => nonnegative k j) source_nonnegative equation
    j i source_positive (connected j i)

/-- The paper's finite spectral-resolvent formula is strictly
positive whenever it is the inverse of a connected shifted graph
Laplacian with nonnegative regular adjacency weights. -/
theorem spectral_graph_resolvent_positive [DecidableEq label]
    {sector : Type*} [Fintype sector] [DecidableEq sector]
    (adjacency : Matrix label label ℝ)
    (adjacency_nonnegative : ∀ i j, 0 ≤ adjacency i j)
    (degree shift : ℝ) (shift_positive : 0 < shift)
    (row_sum : ∀ i, (∑ j, adjacency i j) = degree)
    (connected : ∀ origin target,
      Relation.ReflTransGen
        (fun earlier later => 0 < adjacency later earlier)
        origin target)
    (projectors : sector → Matrix label label ℝ)
    (orthogonal : ∀ s t,
      projectors s * projectors t =
        if s = t then projectors s else 0)
    (complete : (∑ s, projectors s) = 1)
    (eigenvalue : sector → ℝ)
    (eigenvalue_nonnegative : ∀ s, 0 ≤ eigenvalue s)
    (operator_eq :
      spectralKernel projectors (fun s => eigenvalue s + shift) =
        (degree + shift) • (1 : Matrix label label ℝ) - adjacency) :
    ∀ i j,
      0 < spectralResolvent projectors eigenvalue shift i j := by
  have shift_nonzero (s : sector) : eigenvalue s + shift ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (eigenvalue_nonnegative s)
      shift_positive)
  have inverse := (spectral_resolvent_two_sided_inverse projectors
    orthogonal complete eigenvalue shift shift_nonzero).1
  rw [operator_eq] at inverse
  exact shifted_graph_resolvent_positive adjacency
    (spectralResolvent projectors eigenvalue shift)
    adjacency_nonnegative degree shift shift_positive row_sum
    connected inverse

end Continuance.SourcePairFiltering
