import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Pointwise Rayleigh perturbation

This module proves the finite-dimensional ordered-eigenvalue perturbation
bound used in PUB03 Proposition 8.1, beginning with the Rayleigh quotient
estimate and ending with the real symmetric matrix form.
-/

namespace Continuance.TidalReconstruction

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Rayleigh quotient at the same vector changes by at most the operator
norm of the change in the operator. The zero-vector convention is inherited
from Mathlib's Rayleigh quotient. -/
theorem abs_rayleigh_quotient_sub_le_norm
    (A B : E →L[ℝ] E) (x : E) :
    |A.rayleighQuotient x - B.rayleighQuotient x| ≤ ‖A - B‖ := by
  have difference : (A - B).rayleighQuotient x =
      A.rayleighQuotient x - B.rayleighQuotient x := by
    rw [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add]
    simp only [ContinuousLinearMap.rayleighQuotient_neg_apply]
    abel
  rw [← difference]
  exact (A - B).rayleighQuotient_le_norm x

end Rayleigh

section DimensionAndWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Subspaces whose dimensions sum to more than the ambient dimension
share a nonzero vector. This is the dimension step in the min–max proof. -/
theorem exists_nonzero_in_both_of_finrank_sum_gt
    (U V : Submodule ℝ E)
    (h : Module.finrank ℝ E < Module.finrank ℝ U + Module.finrank ℝ V) :
    ∃ x : E, x ≠ 0 ∧ x ∈ U ∧ x ∈ V := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hsup := Submodule.finrank_le (U ⊔ V)
  have hpos : 0 < Module.finrank ℝ ↥(U ⊓ V) := by omega
  have hne : U ⊓ V ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hpos
    omega
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hxne, hx.1, hx.2⟩

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A weighted spectral sum is at least the chosen eigenvalue times the
squared coefficient norm when coefficients above that index vanish. -/
theorem antitone_weighted_square_lower
    (weights coefficients : ι → ℝ) (sorted : Antitone weights) (i : ι)
    (support : ∀ j, i < j → coefficients j = 0) :
    weights i * (∑ j, coefficients j ^ 2) ≤
      ∑ j, weights j * coefficients j ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hji : j ≤ i
  · exact mul_le_mul_of_nonneg_right (sorted hji) (sq_nonneg _)
  · have hij : i < j := lt_of_not_ge hji
    simp [support j hij]

/-- The dual spectral sum bound when coefficients below the chosen index
vanish. -/
theorem antitone_weighted_square_upper
    (weights coefficients : ι → ℝ) (sorted : Antitone weights) (i : ι)
    (support : ∀ j, j < i → coefficients j = 0) :
    (∑ j, weights j * coefficients j ^ 2) ≤
      weights i * (∑ j, coefficients j ^ 2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i ≤ j
  · exact mul_le_mul_of_nonneg_right (sorted hij) (sq_nonneg _)
  · have hji : j < i := lt_of_not_ge hij
    simp [support j hji]

end DimensionAndWeights

section OrderedOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {dimension : ℕ}

/-- The upper part of one basis and lower part of another contain a common
nonzero vector. The two span dimensions add to one more than the ambient
dimension. -/
theorem exists_common_prefix_suffix_vector
    (upper lower : Module.Basis (Fin dimension) ℝ E)
    (i : Fin dimension) :
    let U := Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Iic i) => upper j))
    let V := Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Ici i) => lower j))
    ∃ x : E, x ≠ 0 ∧ x ∈ U ∧ x ∈ V := by
  classical
  intro U V
  have upper_independent :
      LinearIndependent ℝ (fun j : ↥(Finset.Iic i) => upper j) :=
    upper.linearIndependent.comp
      (fun j : ↥(Finset.Iic i) => j.val) Subtype.val_injective
  have lower_independent :
      LinearIndependent ℝ (fun j : ↥(Finset.Ici i) => lower j) :=
    lower.linearIndependent.comp
      (fun j : ↥(Finset.Ici i) => j.val) Subtype.val_injective
  have upper_rank : Module.finrank ℝ U = (Finset.Iic i).card := by
    dsimp [U]
    rw [finrank_span_eq_card upper_independent, Fintype.card_coe]
  have lower_rank : Module.finrank ℝ V = (Finset.Ici i).card := by
    dsimp [V]
    rw [finrank_span_eq_card lower_independent, Fintype.card_coe]
  have ambient_rank : Module.finrank ℝ E = dimension := by
    simpa using Module.finrank_eq_card_basis upper
  have rank_sum :
      Module.finrank ℝ E < Module.finrank ℝ U + Module.finrank ℝ V := by
    rw [upper_rank, lower_rank, ambient_rank, Fin.card_Iic, Fin.card_Ici]
    omega
  exact exists_nonzero_in_both_of_finrank_sum_gt U V rank_sum

omit [FiniteDimensional ℝ E] in
private theorem eigenbasis_coordinate_zero_prefix
    (basis : OrthonormalBasis (Fin dimension) ℝ E)
    (i j : Fin dimension) (hij : i < j) (x : E)
    (hx : x ∈ Submodule.span ℝ
      (Set.range (fun k : ↥(Finset.Iic i) => basis k))) :
    basis.repr x j = 0 := by
  have hset : Set.range (fun k : ↥(Finset.Iic i) => basis k) =
      basis '' Set.Iic i := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iic]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, Finset.mem_Iic.mp k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Finset.mem_Iic.mpr hk⟩, rfl⟩
  rw [hset] at hx
  have hs := (basis.toBasis.mem_span_image).mp hx
  have hn : j ∉ (basis.toBasis.repr x).support := by
    intro hj
    exact (not_le_of_gt hij) (hs hj)
  have hzero : basis.toBasis.repr x j = 0 := by simpa using hn
  simpa only [basis.coe_toBasis_repr_apply] using hzero

omit [FiniteDimensional ℝ E] in
private theorem eigenbasis_coordinate_zero_suffix
    (basis : OrthonormalBasis (Fin dimension) ℝ E)
    (i j : Fin dimension) (hji : j < i) (x : E)
    (hx : x ∈ Submodule.span ℝ
      (Set.range (fun k : ↥(Finset.Ici i) => basis k))) :
    basis.repr x j = 0 := by
  have hset : Set.range (fun k : ↥(Finset.Ici i) => basis k) =
      basis '' Set.Ici i := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, Finset.mem_Ici.mp k.property, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, Finset.mem_Ici.mpr hk⟩, rfl⟩
  rw [hset] at hx
  have hs := (basis.toBasis.mem_span_image).mp hx
  have hn : j ∉ (basis.toBasis.repr x).support := by
    intro hj
    exact (not_le_of_gt hji) (hs hj)
  have hzero : basis.toBasis.repr x j = 0 := by simpa using hn
  simpa only [basis.coe_toBasis_repr_apply] using hzero

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Quadratic form of a symmetric operator in its ordered orthonormal
eigenbasis. -/
theorem symmetric_spectral_quadratic
    (T : E →ₗ[ℝ] E) (symmetric : T.IsSymmetric)
    (rank : Module.finrank ℝ E = dimension) (x : E) :
    ⟪T x, x⟫ = ∑ j : Fin dimension,
      symmetric.eigenvalues rank j *
        ((symmetric.eigenvectorBasis rank).repr x j) ^ 2 := by
  let basis := symmetric.eigenvectorBasis rank
  calc
    ⟪T x, x⟫ = ⟪basis.repr (T x), basis.repr x⟫ :=
      (basis.repr.inner_map_map (T x) x).symm
    _ = ∑ j : Fin dimension,
        (basis.repr (T x) j) * (basis.repr x j) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [symmetric.eigenvectorBasis_apply_self_apply rank x j]
      dsimp [basis]
      ring

omit [FiniteDimensional ℝ E] in
private theorem eigenbasis_norm_sq
    (basis : OrthonormalBasis (Fin dimension) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ j : Fin dimension, (basis.repr x j) ^ 2 := by
  rw [← basis.repr.norm_map x]
  exact EuclideanSpace.real_norm_sq_eq (basis.repr x)

/-- On the span of the first eigenvectors, the quadratic form is at least
the indexed eigenvalue times the squared norm. -/
theorem symmetric_quadratic_lower_on_prefix
    (T : E →ₗ[ℝ] E) (symmetric : T.IsSymmetric)
    (rank : Module.finrank ℝ E = dimension) (i : Fin dimension)
    (x : E)
    (hx : x ∈ Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Iic i) =>
        symmetric.eigenvectorBasis rank j))) :
    symmetric.eigenvalues rank i * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  let basis := symmetric.eigenvectorBasis rank
  have support : ∀ j, i < j → basis.repr x j = 0 := by
    intro j hij
    exact eigenbasis_coordinate_zero_prefix basis i j hij x hx
  rw [symmetric_spectral_quadratic T symmetric rank x,
    eigenbasis_norm_sq basis x]
  exact antitone_weighted_square_lower
    (symmetric.eigenvalues rank) (fun j => basis.repr x j)
    (symmetric.eigenvalues_antitone rank) i support

/-- On the span of the last eigenvectors, the quadratic form is at most
the indexed eigenvalue times the squared norm. -/
theorem symmetric_quadratic_upper_on_suffix
    (T : E →ₗ[ℝ] E) (symmetric : T.IsSymmetric)
    (rank : Module.finrank ℝ E = dimension) (i : Fin dimension)
    (x : E)
    (hx : x ∈ Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Ici i) =>
        symmetric.eigenvectorBasis rank j))) :
    ⟪T x, x⟫ ≤ symmetric.eigenvalues rank i * ‖x‖ ^ 2 := by
  let basis := symmetric.eigenvectorBasis rank
  have support : ∀ j, j < i → basis.repr x j = 0 := by
    intro j hji
    exact eigenbasis_coordinate_zero_suffix basis i j hji x hx
  rw [symmetric_spectral_quadratic T symmetric rank x,
    eigenbasis_norm_sq basis x]
  exact antitone_weighted_square_upper
    (symmetric.eigenvalues rank) (fun j => basis.repr x j)
    (symmetric.eigenvalues_antitone rank) i support

/-- One-sided Weyl bound for the ordered eigenvalues of two real symmetric
operators. -/
theorem ordered_eigenvalue_sub_le_operator_norm
    (A B : E →L[ℝ] E)
    (symmetricA : A.toLinearMap.IsSymmetric)
    (symmetricB : B.toLinearMap.IsSymmetric)
    (rank : Module.finrank ℝ E = dimension)
    (i : Fin dimension) :
    symmetricA.eigenvalues rank i - symmetricB.eigenvalues rank i ≤
      ‖A - B‖ := by
  obtain ⟨x, hx, hxU, hxV⟩ :=
    exists_common_prefix_suffix_vector
      (symmetricA.eigenvectorBasis rank).toBasis
      (symmetricB.eigenvectorBasis rank).toBasis i
  have hxU' : x ∈ Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Iic i) =>
        symmetricA.eigenvectorBasis rank j)) := by
    simpa only [OrthonormalBasis.coe_toBasis] using hxU
  have hxV' : x ∈ Submodule.span ℝ
      (Set.range (fun j : ↥(Finset.Ici i) =>
        symmetricB.eigenvectorBasis rank j)) := by
    simpa only [OrthonormalBasis.coe_toBasis] using hxV
  have lower := symmetric_quadratic_lower_on_prefix
    A.toLinearMap symmetricA rank i x hxU'
  have upper := symmetric_quadratic_upper_on_suffix
    B.toLinearMap symmetricB rank i x hxV'
  change symmetricA.eigenvalues rank i * ‖x‖ ^ 2 ≤ ⟪A x, x⟫ at lower
  change ⟪B x, x⟫ ≤ symmetricB.eigenvalues rank i * ‖x‖ ^ 2 at upper
  have positive_norm : 0 < ‖x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hx)
  have quotient_bound := abs_rayleigh_quotient_sub_le_norm A B x
  have one_sided :
      A.rayleighQuotient x - B.rayleighQuotient x ≤ ‖A - B‖ :=
    (le_abs_self _).trans quotient_bound
  have quadratic_change :
      ⟪A x, x⟫ - ⟪B x, x⟫ ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    have hdiv :
        (⟪A x, x⟫ - ⟪B x, x⟫) / ‖x‖ ^ 2 ≤ ‖A - B‖ := by
      simpa [ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, sub_div] using one_sided
    exact (div_le_iff₀ positive_norm).mp hdiv
  have scaled :
      (symmetricA.eigenvalues rank i - symmetricB.eigenvalues rank i) *
          ‖x‖ ^ 2 ≤ ‖A - B‖ * ‖x‖ ^ 2 := by
    nlinarith
  exact (mul_le_mul_iff_of_pos_right positive_norm).mp scaled

/-- Weyl's operator-norm perturbation bound, with eigenvalues sorted in
decreasing order and counted with multiplicity. -/
theorem abs_ordered_eigenvalue_sub_le_operator_norm
    (A B : E →L[ℝ] E)
    (symmetricA : A.toLinearMap.IsSymmetric)
    (symmetricB : B.toLinearMap.IsSymmetric)
    (rank : Module.finrank ℝ E = dimension)
    (i : Fin dimension) :
    |symmetricA.eigenvalues rank i -
        symmetricB.eigenvalues rank i| ≤ ‖A - B‖ := by
  have forward := ordered_eigenvalue_sub_le_operator_norm
    A B symmetricA symmetricB rank i
  have reverse := ordered_eigenvalue_sub_le_operator_norm
    B A symmetricB symmetricA rank i
  rw [norm_sub_rev] at reverse
  exact abs_le.mpr ⟨by linarith, forward⟩

end OrderedOperators

section Matrices

open scoped Matrix.Norms.L2Operator

variable {dimension : ℕ}

/-- Matrix Weyl bound with the canonical decreasing-order index. -/
theorem abs_ordered_matrix_eigenvalues_zero_sub_le_operator_norm
    (A B : Matrix (Fin dimension) (Fin dimension) ℝ)
    (symmetricA : A.IsHermitian) (symmetricB : B.IsHermitian)
    (i : Fin (Fintype.card (Fin dimension))) :
    |symmetricA.eigenvalues₀ i - symmetricB.eigenvalues₀ i| ≤ ‖A - B‖ := by
  let opA := (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) A
  let opB := (Matrix.toEuclideanCLM (n := Fin dimension) (𝕜 := ℝ)) B
  have selfAdjointA : opA.toLinearMap.IsSymmetric := by
    simpa [opA, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr symmetricA)
  have selfAdjointB : opB.toLinearMap.IsSymmetric := by
    simpa [opB, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr symmetricB)
  have h := abs_ordered_eigenvalue_sub_le_operator_norm
    opA opB selfAdjointA selfAdjointB finrank_euclideanSpace i
  change |symmetricA.eigenvalues₀ i - symmetricB.eigenvalues₀ i| ≤
    ‖opA - opB‖ at h
  simpa only [opA, opB, Matrix.cstar_norm_def, map_sub] using h

/-- Every ordered eigenvalue of two real symmetric matrices differs by at
most the Euclidean operator norm of their difference. -/
theorem abs_ordered_matrix_eigenvalue_sub_le_operator_norm
    (A B : Matrix (Fin dimension) (Fin dimension) ℝ)
    (symmetricA : A.IsHermitian) (symmetricB : B.IsHermitian)
    (i : Fin dimension) :
    |symmetricA.eigenvalues i - symmetricB.eigenvalues i| ≤ ‖A - B‖ := by
  let j : Fin (Fintype.card (Fin dimension)) :=
    (Fintype.equivOfCardEq
      (Fintype.card_fin (Fintype.card (Fin dimension)))).symm i
  simpa only [Matrix.IsHermitian.eigenvalues, j] using
    abs_ordered_matrix_eigenvalues_zero_sub_le_operator_norm A B symmetricA symmetricB j

end Matrices

end Continuance.TidalReconstruction
