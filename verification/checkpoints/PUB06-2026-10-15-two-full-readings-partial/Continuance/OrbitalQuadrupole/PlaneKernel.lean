import Continuance.OrbitalQuadrupole.Readout
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Data.Sym.Card

/-!
# PUB06 Theorem 3.1: plane-turn null-space geometry

The graph joins sampled normals when their dot product is nonzero. These
lemmas prove the eigenvalue propagation used by the paper's dimension
count. The dimension formula itself is a separate obligation.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix
open scoped InnerProductSpace

/-- The paper's five-dimensional ambient tensor type as a linear subspace
of symmetric trace-free three-by-three real matrices. -/
def stfSubspace : Submodule ℝ Tensor3 where
  carrier := {Q | IsSTF Q}
  zero_mem' := by simp [IsSTF]
  add_mem' := by
    intro A B hA hB
    exact ⟨by simp [Matrix.transpose_add, hA.1, hB.1],
      by simp [Matrix.trace_add, hA.2, hB.2]⟩
  smul_mem' := by
    intro c A hA
    exact ⟨by simp [Matrix.transpose_smul, hA.1],
      by simp [Matrix.trace_smul, hA.2]⟩

theorem plane_readout_add (A B : Tensor3) (n : Vector3) :
    planeReadout (A + B) n = planeReadout A n + planeReadout B n := by
  ext i
  simp [planeReadout, planeProjection, Matrix.add_mulVec,
    dotProduct_add, Pi.add_apply]
  ring

theorem plane_readout_smul (c : ℝ) (A : Tensor3) (n : Vector3) :
    planeReadout (c • A) n = c • planeReadout A n := by
  ext i
  simp [planeReadout, planeProjection, smul_mulVec,
    dotProduct_smul, Pi.smul_apply]
  ring

def planeObservation {ι : Type*} (ell : ι → Vector3) :
    stfSubspace →ₗ[ℝ] (ι → Vector3) where
  toFun Q j := planeReadout Q.val (ell j)
  map_add' := by
    intro A B
    funext j
    exact plane_readout_add A B (ell j)
  map_smul' := by
    intro c A
    funext j
    exact plane_readout_smul c A (ell j)

def stfCoordinates : stfSubspace →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun Q := ![Q.val 0 0, Q.val 1 1, Q.val 0 1, Q.val 0 2, Q.val 1 2]
  map_add' := by
    intro A B
    ext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c A
    ext i
    fin_cases i <;> rfl

def stfMatrix (v : Fin 5 → ℝ) : Tensor3 :=
  ![![v 0, v 2, v 3],
    ![v 2, v 1, v 4],
    ![v 3, v 4, -v 0 - v 1]]

theorem stf_matrix_is_stf (v : Fin 5 → ℝ) : IsSTF (stfMatrix v) := by
  constructor
  · ext i j
    change stfMatrix v j i = stfMatrix v i j
    fin_cases i <;> fin_cases j <;> simp [stfMatrix]
  · simp [stfMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

theorem stf_coordinates_reconstruct (Q : stfSubspace) :
    stfMatrix (stfCoordinates Q) = Q.val := by
  have hsym := Q.property.1
  have htrace := Q.property.2
  have h20 : Q.val 2 0 = Q.val 0 2 := by
    have h := congrFun (congrFun hsym 0) 2
    simpa [Matrix.transpose_apply] using h
  have h21 : Q.val 2 1 = Q.val 1 2 := by
    have h := congrFun (congrFun hsym 1) 2
    simpa [Matrix.transpose_apply] using h
  have h10 : Q.val 1 0 = Q.val 0 1 := by
    have h := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have h22 : Q.val 2 2 = -Q.val 0 0 - Q.val 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_three] at htrace
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stfMatrix, stfCoordinates, h10, h20, h21, h22]

theorem stf_coordinates_of_matrix (v : Fin 5 → ℝ) :
    stfCoordinates ⟨stfMatrix v, stf_matrix_is_stf v⟩ = v := by
  ext i
  fin_cases i <;> simp [stfCoordinates, stfMatrix]

noncomputable def stfCoordinateEquiv : stfSubspace ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  LinearEquiv.ofBijective stfCoordinates ⟨by
    intro A B h
    apply Subtype.ext
    rw [← stf_coordinates_reconstruct A, ← stf_coordinates_reconstruct B, h], by
    intro v
    exact ⟨⟨stfMatrix v, stf_matrix_is_stf v⟩, stf_coordinates_of_matrix v⟩⟩

theorem stf_finrank_five : Module.finrank ℝ stfSubspace = 5 := by
  simpa using stfCoordinateEquiv.finrank_eq

/-- Real symmetric matrices, in any finite coordinate basis. -/
def symmetricMatrixSubspace (n : Type*) [Fintype n] :
    Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | A.transpose = A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change A.transpose = A at hA
    change B.transpose = B at hB
    simp [Matrix.transpose_add, hA, hB]
  smul_mem' := by
    intro c A hA
    change A.transpose = A at hA
    simp [Matrix.transpose_smul, hA]

/-- A symmetric matrix is determined by one entry for each unordered pair
of basis indices. -/
def symmetricMatrixCoordinates {n : Type*} [Fintype n] :
    symmetricMatrixSubspace n →ₗ[ℝ] (Sym2 n → ℝ) where
  toFun A := Sym2.lift ⟨A.val, fun i j =>
    ((Matrix.IsSymm.ext_iff.mp A.property) j i)⟩
  map_add' := by
    intro A B
    funext z
    induction z using Sym2.ind with
    | _ i j =>
      simp [Sym2.lift_mk, Matrix.add_apply]
  map_smul' := by
    intro c A
    funext z
    induction z using Sym2.ind with
    | _ i j =>
      simp [Sym2.lift_mk, Matrix.smul_apply]

def symmetricMatrixFromCoordinates {n : Type*} [Fintype n]
    (f : Sym2 n → ℝ) : Matrix n n ℝ := fun i j => f s(i, j)

theorem symmetric_matrix_from_coordinates_symm {n : Type*} [Fintype n]
    (f : Sym2 n → ℝ) :
    (symmetricMatrixFromCoordinates f).transpose =
      symmetricMatrixFromCoordinates f := by
  ext i j
  simp [symmetricMatrixFromCoordinates, Sym2.eq_swap]

theorem symmetric_matrix_coordinates_from {n : Type*} [Fintype n]
    (f : Sym2 n → ℝ) :
    symmetricMatrixCoordinates
      ⟨symmetricMatrixFromCoordinates f,
        symmetric_matrix_from_coordinates_symm f⟩ = f := by
  funext z
  induction z using Sym2.ind with
  | _ i j => simp [symmetricMatrixCoordinates,
      symmetricMatrixFromCoordinates, Sym2.lift_mk]

theorem symmetric_matrix_from_coordinates_reconstruct {n : Type*}
    [Fintype n] (A : symmetricMatrixSubspace n) :
    symmetricMatrixFromCoordinates (symmetricMatrixCoordinates A) = A.val := by
  ext i j
  simp [symmetricMatrixFromCoordinates, symmetricMatrixCoordinates,
    Sym2.lift_mk]

noncomputable def symmetricMatrixCoordinateEquiv {n : Type*} [Fintype n] :
    symmetricMatrixSubspace n ≃ₗ[ℝ] (Sym2 n → ℝ) :=
  LinearEquiv.ofBijective symmetricMatrixCoordinates ⟨by
    intro A B h
    apply Subtype.ext
    rw [← symmetric_matrix_from_coordinates_reconstruct A,
      ← symmetric_matrix_from_coordinates_reconstruct B, h], by
    intro f
    exact ⟨⟨symmetricMatrixFromCoordinates f,
      symmetric_matrix_from_coordinates_symm f⟩,
      symmetric_matrix_coordinates_from f⟩⟩

theorem symmetric_matrix_finrank {n : Type*} [Fintype n] :
    Module.finrank ℝ (symmetricMatrixSubspace n) =
      (Fintype.card n + 1).choose 2 := by
  calc
    Module.finrank ℝ (symmetricMatrixSubspace n) =
        Module.finrank ℝ (Sym2 n → ℝ) :=
      symmetricMatrixCoordinateEquiv.finrank_eq
    _ = Fintype.card (Sym2 n) := by simp
    _ = (Fintype.card n + 1).choose 2 := Sym2.card

theorem symmetric_matrix_finrank_fin (s : ℕ) :
    Module.finrank ℝ (symmetricMatrixSubspace (Fin s)) =
      s * (s + 1) / 2 := by
  rw [symmetric_matrix_finrank, Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- The trace constraint on abstract block parameters: one scalar on each
sampled component and a symmetric matrix on the unused directions. -/
def planeBlockParameterTrace {C : Type*} [Fintype C] (width : C → ℝ)
    (s : ℕ) : ((C → ℝ) × symmetricMatrixSubspace (Fin s)) →ₗ[ℝ] ℝ where
  toFun p := (∑ c, width c * p.1 c) + p.2.val.trace
  map_add' := by
    intro p q
    simp [Matrix.trace_add, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' := by
    intro a p
    simp [Matrix.trace_smul, Finset.mul_sum, mul_add, mul_left_comm]

theorem plane_block_parameter_trace_nonzero {C : Type*} [Fintype C]
    (width : C → ℝ) (s : ℕ) (c : C) (hc : width c ≠ 0) :
    planeBlockParameterTrace width s ≠ 0 := by
  classical
  intro hzero
  have hvalue := congrArg
    (fun f : ((C → ℝ) × symmetricMatrixSubspace (Fin s)) →ₗ[ℝ] ℝ =>
      f ((Pi.single c (1 : ℝ) : C → ℝ), 0)) hzero
  have hsum : (∑ d, width d * (Pi.single c (1 : ℝ) : C → ℝ) d) =
      width c := by simp [Pi.single_apply]
  simp [planeBlockParameterTrace, hsum] at hvalue
  exact hc hvalue

/-- Before identifying parameters with actual invisible tensors, their
single trace equation has the manuscript's numerical dimension. -/
theorem plane_block_parameter_trace_kernel_finrank {C : Type*} [Fintype C]
    (width : C → ℝ) (s : ℕ) (c : C) (hc : width c ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (planeBlockParameterTrace width s)) =
      Fintype.card C + s * (s + 1) / 2 - 1 := by
  have hnonzero := plane_block_parameter_trace_nonzero width s c hc
  have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero hnonzero
  have hdomain : Module.finrank ℝ
      ((C → ℝ) × symmetricMatrixSubspace (Fin s)) =
      Fintype.card C + s * (s + 1) / 2 := by
    simp [symmetric_matrix_finrank_fin]
  rw [hdomain] at hrank
  omega

def planeNormalAdjacent {ι : Type*} (ell : ι → Vector3) (i j : ι) : Prop :=
  ell i ⬝ᵥ ell j ≠ 0

theorem plane_normal_adjacent_symmetric {ι : Type*} (ell : ι → Vector3)
    {i j : ι} (h : planeNormalAdjacent ell i j) :
    planeNormalAdjacent ell j i := by
  unfold planeNormalAdjacent at *
  rwa [dotProduct_comm]

theorem plane_normal_path_symmetric {ι : Type*} (ell : ι → Vector3)
    {i j : ι}
    (h : Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    Relation.ReflTransGen (planeNormalAdjacent ell) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
      exact (Relation.ReflTransGen.single
        (plane_normal_adjacent_symmetric ell hbc)).trans ih

theorem plane_distinct_components_orthogonal {ι : Type*} (ell : ι → Vector3)
    {i j k l : ι}
    (hik : Relation.ReflTransGen (planeNormalAdjacent ell) i k)
    (hjl : Relation.ReflTransGen (planeNormalAdjacent ell) j l)
    (hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    ell k ⬝ᵥ ell l = 0 := by
  by_contra hnonzero
  apply hij
  exact (hik.trans (Relation.ReflTransGen.single hnonzero)).trans
    (plane_normal_path_symmetric ell hjl)

def planeComponentSpan {ι : Type*} (ell : ι → Vector3) (i : ι) :
    Submodule ℝ Vector3 :=
  Submodule.span ℝ (Set.range (fun j : {j : ι //
    Relation.ReflTransGen (planeNormalAdjacent ell) i j} => ell j.val))

theorem plane_component_self_mem {ι : Type*} (ell : ι → Vector3) (i : ι) :
    ell i ∈ planeComponentSpan ell i := by
  apply Submodule.subset_span
  exact ⟨⟨i, Relation.ReflTransGen.refl⟩, rfl⟩

theorem plane_distinct_component_spans_orthogonal {ι : Type*}
    (ell : ι → Vector3) {i j : ι}
    (hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j)
    (v w : Vector3) (hv : v ∈ planeComponentSpan ell i)
    (hw : w ∈ planeComponentSpan ell j) :
    v ⬝ᵥ w = 0 := by
  unfold planeComponentSpan at hv hw
  induction hv, hw using Submodule.span_induction₂ with
  | mem_mem v w hv hw =>
      rcases hv with ⟨⟨k, hik⟩, rfl⟩
      rcases hw with ⟨⟨l, hjl⟩, rfl⟩
      exact plane_distinct_components_orthogonal ell hik hjl hij
  | zero_left => simp
  | zero_right => simp
  | add_left a b w _ _ _ ha hb => simpa [dotProduct_add] using congrArg₂ (· + ·) ha hb
  | add_right v a b _ _ _ ha hb => simpa [dotProduct_add] using congrArg₂ (· + ·) ha hb
  | smul_left a v w _ _ h => simpa [smul_dotProduct] using congrArg (a * ·) h
  | smul_right a v w _ _ h => simpa [dotProduct_smul] using congrArg (a * ·) h

theorem plane_distinct_components_one_small {ι : Type*}
    (ell : ι → Vector3) {i j : ι}
    (hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    Module.finrank ℝ (planeComponentSpan ell i) ≤ 1 ∨
      Module.finrank ℝ (planeComponentSpan ell j) ≤ 1 := by
  have hdisj : Disjoint (planeComponentSpan ell i) (planeComponentSpan ell j) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hw
    exact dotProduct_self_eq_zero.mp
      (plane_distinct_component_spans_orthogonal ell hij v v hv hw)
  have hbound := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have hthree : Module.finrank ℝ Vector3 = 3 := by simp [Vector3]
  rw [hthree] at hbound
  omega

theorem plane_kernel_edge_eigenvalue (Q : Tensor3)
    (hsym : Q.transpose = Q) (n m : Vector3)
    (hn : planeReadout Q n = 0) (hm : planeReadout Q m = 0)
    (hadj : n ⬝ᵥ m ≠ 0) :
    apsidalReadout Q n = apsidalReadout Q m := by
  have hn' := (plane_readout_zero_iff Q n).mp hn
  have hm' := (plane_readout_zero_iff Q m).mp hm
  have hcomm : n ⬝ᵥ (Q *ᵥ m) = m ⬝ᵥ (Q *ᵥ n) := by
    exact (show Q.IsSymm from hsym).dotProduct_mulVec_comm
  rw [hm', hn', dotProduct_smul, dotProduct_smul,
    dotProduct_comm m n] at hcomm
  exact mul_right_cancel₀ hadj hcomm.symm

theorem plane_kernel_path_eigenvalue {ι : Type*} (ell : ι → Vector3)
    (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ i, planeReadout Q (ell i) = 0)
    {i j : ι} (hpath : Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    apsidalReadout Q (ell i) = apsidalReadout Q (ell j) := by
  induction hpath with
  | refl => rfl
  | @tail b c hab hbc ih =>
      exact ih.trans (plane_kernel_edge_eigenvalue Q hsym (ell b) (ell c)
        (hzero b) (hzero c) hbc)

/-- An invisible symmetric tensor acts as one scalar on the entire linear
span of every graph component, not just on its sampled generators. -/
theorem plane_kernel_component_scalar {ι : Type*} (ell : ι → Vector3)
    (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0) (i : ι) (v : Vector3)
    (hv : v ∈ Submodule.span ℝ
      (Set.range (fun j : {j : ι //
        Relation.ReflTransGen (planeNormalAdjacent ell) i j} => ell j.val))) :
    Q *ᵥ v = apsidalReadout Q (ell i) • v := by
  let L : Vector3 →ₗ[ℝ] Vector3 := Q.mulVecLin -
    (apsidalReadout Q (ell i)) • LinearMap.id
  have hspan : Submodule.span ℝ
      (Set.range (fun j : {j : ι //
        Relation.ReflTransGen (planeNormalAdjacent ell) i j} => ell j.val)) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    have heig := (plane_readout_zero_iff Q (ell j.val)).mp (hzero j.val)
    rw [← plane_kernel_path_eigenvalue ell Q hsym hzero j.property] at heig
    simp [LinearMap.mem_ker, L, heig]
  have hmem := hspan hv
  apply sub_eq_zero.mp
  simpa [LinearMap.mem_ker, L, Matrix.mulVecLin_apply] using hmem

/-- The connected, full-span condition in the manuscript is sufficient for
injectivity of the complete plane-turn readings on STF tensors. -/
theorem plane_kernel_connected_full_span_zero {ι : Type*} (ell : ι → Vector3)
    (i : ι)
    (hconnected : ∀ j, Relation.ReflTransGen (planeNormalAdjacent ell) i j)
    (hspan : Submodule.span ℝ (Set.range ell) = ⊤)
    (Q : Tensor3) (hSTF : IsSTF Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0) :
    Q = 0 := by
  let alpha := apsidalReadout Q (ell i)
  let L : Vector3 →ₗ[ℝ] Vector3 := Q.mulVecLin - alpha • LinearMap.id
  have hgen : ∀ j, L (ell j) = 0 := by
    intro j
    have heig := (plane_readout_zero_iff Q (ell j)).mp (hzero j)
    rw [← plane_kernel_path_eigenvalue ell Q hSTF.1 hzero (hconnected j)] at heig
    simp [L, alpha, heig]
  have hker : Submodule.span ℝ (Set.range ell) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    simp [LinearMap.mem_ker] at hgen ⊢
    exact hgen j
  have hall (v : Vector3) : Q *ᵥ v = alpha • v := by
    have hv : v ∈ Submodule.span ℝ (Set.range ell) := by
      rw [hspan]
      trivial
    have hLv := hker hv
    apply sub_eq_zero.mp
    simpa [LinearMap.mem_ker, L, Matrix.mulVecLin_apply] using hLv
  have hdiag (j : Fin 3) : Q j j = alpha := by
    have h := congrFun (hall (Pi.single j 1)) j
    simpa [Matrix.mulVec_single_one] using h
  have halpha : alpha = 0 := by
    have htr : Q.trace = 3 * alpha := by
      simp [Matrix.trace, hdiag]
    linarith [hSTF.2]
  ext j k
  have h := congrFun (hall (Pi.single k 1)) j
  simpa [Matrix.mulVec_single_one, halpha] using h

/-- A missing sampled direction produces an explicit, nonzero STF tensor
that every normal orthogonal to that direction fails to detect. -/
noncomputable def orthogonalWitnessTensor (w : Vector3) : Tensor3 :=
  vecMulVec w w - ((w ⬝ᵥ w) / 3 : ℝ) • 1

theorem orthogonal_witness_stf (w : Vector3) :
    IsSTF (orthogonalWitnessTensor w) := by
  constructor
  · ext i j
    simp [orthogonalWitnessTensor, vecMulVec_apply, Matrix.transpose_apply,
      Matrix.one_apply, eq_comm, mul_comm]
  · simp [orthogonalWitnessTensor, Matrix.trace_sub,
      Matrix.trace_vecMulVec, Matrix.trace_smul, Matrix.trace_one]

theorem orthogonal_witness_action (w n : Vector3) (horth : w ⬝ᵥ n = 0) :
    orthogonalWitnessTensor w *ᵥ n = -((w ⬝ᵥ w) / 3 : ℝ) • n := by
  simp [orthogonalWitnessTensor, Matrix.sub_mulVec,
    Matrix.vecMulVec_mulVec, smul_mulVec, horth]

theorem orthogonal_witness_invisible (w n : Vector3)
    (horth : w ⬝ᵥ n = 0) (hunit : n ⬝ᵥ n = 1) :
    planeReadout (orthogonalWitnessTensor w) n = 0 := by
  apply (plane_readout_zero_iff _ _).mpr
  rw [orthogonal_witness_action w n horth]
  have hs : apsidalReadout (orthogonalWitnessTensor w) n =
      -((w ⬝ᵥ w) / 3 : ℝ) * (n ⬝ᵥ n) := by
    simp [apsidalReadout, orthogonal_witness_action w n horth,
      dotProduct_smul]
  rw [hs]
  rw [hunit]
  simp

theorem orthogonal_witness_nonzero (w : Vector3) (hw : w ≠ 0) :
    orthogonalWitnessTensor w ≠ 0 := by
  have hww : w ⬝ᵥ w ≠ 0 := (dotProduct_self_eq_zero.not).mpr hw
  have hQw : orthogonalWitnessTensor w *ᵥ w =
      ((2 / 3 : ℝ) * (w ⬝ᵥ w)) • w := by
    ext i
    simp [orthogonalWitnessTensor, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, smul_mulVec, Pi.smul_apply]
    ring
  intro hQ
  have hzero : ((2 / 3 : ℝ) * (w ⬝ᵥ w)) • w = 0 := by
    simpa [hQ] using hQw.symm
  exact (smul_ne_zero (mul_ne_zero (by norm_num) hww) hw) hzero

theorem plane_kernel_of_orthogonal_direction {ι : Type*} (ell : ι → Vector3)
    (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    (w : Vector3) (hw : w ≠ 0) (horth : ∀ j, w ⬝ᵥ ell j = 0) :
    ∃ Q : Tensor3, IsSTF Q ∧ Q ≠ 0 ∧
      ∀ j, planeReadout Q (ell j) = 0 := by
  exact ⟨orthogonalWitnessTensor w, orthogonal_witness_stf w,
    orthogonal_witness_nonzero w hw,
    fun j => orthogonal_witness_invisible w (ell j) (horth j) (hunit j)⟩

/-- A proper sampled span has a nonzero vector orthogonal to every normal. -/
theorem plane_exists_orthogonal_direction_of_proper_span {ι : Type*}
    (ell : ι → Vector3)
    (hspan : Submodule.span ℝ (Set.range ell) ≠ ⊤) :
    ∃ w : Vector3, w ≠ 0 ∧ ∀ j, w ⬝ᵥ ell j = 0 := by
  let e : Vector3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ (Set.range (fun j => e (ell j)))
  have hrange : Set.range (fun j => e (ell j)) = e '' Set.range ell := by
    ext x
    simp [Set.mem_range, Set.mem_image]
  have hU : U ≠ ⊤ := by
    intro htop
    apply hspan
    apply Submodule.eq_top_iff'.mpr
    intro x
    have hx : e x ∈ U := by rw [htop]; trivial
    have himage : e x ∈ Submodule.span ℝ (e '' Set.range ell) := by
      simpa only [U, hrange] using hx
    exact (Submodule.apply_mem_span_image_iff_mem_span e.injective).mp himage
  have hUorth : Uᗮ ≠ ⊥ := by
    intro hbot
    exact hU (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨v, hv, hv0⟩ := (Uᗮ).ne_bot_iff.mp hUorth
  let w : Vector3 := e.symm v
  have hw : w ≠ 0 := by
    intro hz
    apply hv0
    have h := congrArg e hz
    simpa [w, e] using h
  refine ⟨w, hw, ?_⟩
  intro j
  have hgen : e (ell j) ∈ U := Submodule.subset_span (Set.mem_range_self j)
  have hinner : ⟪e (ell j), v⟫_ℝ = 0 :=
    U.inner_right_of_mem_orthogonal hgen hv
  have hwv : w = v.ofLp := rfl
  simpa [EuclideanSpace.inner_eq_star_dotProduct, hwv, e] using hinner

theorem plane_kernel_proper_span_noninjective {ι : Type*} (ell : ι → Vector3)
    (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    (hspan : Submodule.span ℝ (Set.range ell) ≠ ⊤) :
    ∃ Q : Tensor3, IsSTF Q ∧ Q ≠ 0 ∧
      ∀ j, planeReadout Q (ell j) = 0 := by
  obtain ⟨w, hw, horth⟩ :=
    plane_exists_orthogonal_direction_of_proper_span ell hspan
  exact plane_kernel_of_orthogonal_direction ell hunit w hw horth

theorem plane_observation_connected_full_span_injective {ι : Type*}
    (ell : ι → Vector3) (i : ι)
    (hconnected : ∀ j, Relation.ReflTransGen (planeNormalAdjacent ell) i j)
    (hspan : Submodule.span ℝ (Set.range ell) = ⊤) :
    Function.Injective (planeObservation ell) := by
  intro A B hab
  have hobs : planeObservation ell (A - B) = 0 := by
    rw [map_sub, hab, sub_self]
  have hzero : ∀ j, planeReadout (A - B).val (ell j) = 0 := by
    intro j
    have hj := congrFun hobs j
    simpa [planeObservation] using hj
  have hQzero := plane_kernel_connected_full_span_zero ell i hconnected hspan
    (A - B).val (A - B).property hzero
  exact sub_eq_zero.mp (Subtype.ext hQzero)

theorem plane_observation_proper_span_not_injective {ι : Type*}
    (ell : ι → Vector3) (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    (hspan : Submodule.span ℝ (Set.range ell) ≠ ⊤) :
    ¬ Function.Injective (planeObservation ell) := by
  obtain ⟨Q, hSTF, hQ, hzero⟩ :=
    plane_kernel_proper_span_noninjective ell hunit hspan
  let q : stfSubspace := ⟨Q, hSTF⟩
  have hq0 : q ≠ 0 := by
    intro h
    exact hQ (congrArg Subtype.val h)
  have hobs : planeObservation ell q = 0 := by
    funext j
    exact hzero j
  intro hinj
  exact hq0 (hinj (hobs.trans (map_zero (planeObservation ell)).symm))

theorem orthogonal_witness_parallel_action (w n : Vector3) (a : ℝ)
    (hparallel : n = a • w) :
    orthogonalWitnessTensor w *ᵥ n =
      ((2 / 3 : ℝ) * (w ⬝ᵥ w)) • n := by
  subst n
  ext i
  simp [orthogonalWitnessTensor, Matrix.sub_mulVec,
    Matrix.vecMulVec_mulVec, smul_mulVec, dotProduct_smul, Pi.smul_apply]
  ring

theorem orthogonal_witness_parallel_invisible (w n : Vector3) (a : ℝ)
    (hparallel : n = a • w) (hunit : n ⬝ᵥ n = 1) :
    planeReadout (orthogonalWitnessTensor w) n = 0 := by
  apply (plane_readout_zero_iff _ _).mpr
  rw [orthogonal_witness_parallel_action w n a hparallel]
  have hs : apsidalReadout (orthogonalWitnessTensor w) n =
      ((2 / 3 : ℝ) * (w ⬝ᵥ w)) * (n ⬝ᵥ n) := by
    simp [apsidalReadout, orthogonal_witness_parallel_action w n a hparallel,
      dotProduct_smul]
  rw [hs, hunit]
  simp

theorem plane_kernel_of_binary_component {ι : Type*} (ell : ι → Vector3)
    (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    (w : Vector3) (hw : w ≠ 0)
    (hbinary : ∀ j, (∃ a : ℝ, ell j = a • w) ∨ w ⬝ᵥ ell j = 0) :
    ∃ Q : Tensor3, IsSTF Q ∧ Q ≠ 0 ∧
      ∀ j, planeReadout Q (ell j) = 0 := by
  refine ⟨orthogonalWitnessTensor w, orthogonal_witness_stf w,
    orthogonal_witness_nonzero w hw, ?_⟩
  intro j
  rcases hbinary j with ⟨a, ha⟩ | horth
  · exact orthogonal_witness_parallel_invisible w (ell j) a ha (hunit j)
  · exact orthogonal_witness_invisible w (ell j) horth (hunit j)

/-- When a graph component spans a line, every sampled normal is either on
that line or perpendicular to it. -/
theorem plane_component_line_binary {ι : Type*} (ell : ι → Vector3)
    (hunit : ∀ j, ell j ⬝ᵥ ell j = 1) (i : ι)
    (hsmall : Module.finrank ℝ (planeComponentSpan ell i) ≤ 1) :
    ∀ j, (∃ a : ℝ, ell j = a • ell i) ∨ ell i ⬝ᵥ ell j = 0 := by
  have hi0 : ell i ≠ 0 := by
    intro hz
    have hu := hunit i
    simp [hz] at hu
  have hpos : 0 < Module.finrank ℝ (planeComponentSpan ell i) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨ell i, plane_component_self_mem ell i⟩,
      fun hz => hi0 (congrArg Subtype.val hz)⟩
  have hdim : Module.finrank ℝ (planeComponentSpan ell i) = 1 := by omega
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one
    hdim (plane_component_self_mem ell i) hi0
  intro j
  by_cases hpath : Relation.ReflTransGen (planeNormalAdjacent ell) i j
  · left
    have hmem : ell j ∈ planeComponentSpan ell i :=
      Submodule.subset_span ⟨⟨j, hpath⟩, rfl⟩
    rw [hline] at hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨a, ha.symm⟩
  · right
    by_contra hdot
    exact hpath (Relation.ReflTransGen.single hdot)

/-- A disconnected normal graph has a nonzero STF tensor invisible to all
plane readings, provided each sampled normal is unit length. -/
theorem plane_kernel_disconnected_noninjective {ι : Type*} (ell : ι → Vector3)
    (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    {i j : ι} (hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    ∃ Q : Tensor3, IsSTF Q ∧ Q ≠ 0 ∧
      ∀ k, planeReadout Q (ell k) = 0 := by
  rcases plane_distinct_components_one_small ell hij with hsmall | hsmall
  · have hi0 : ell i ≠ 0 := by
      intro hz
      have hu := hunit i
      simp [hz] at hu
    exact plane_kernel_of_binary_component ell hunit (ell i) hi0
      (plane_component_line_binary ell hunit i hsmall)
  · have hj0 : ell j ≠ 0 := by
      intro hz
      have hu := hunit j
      simp [hz] at hu
    have hji : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) j i := by
      intro h
      exact hij (plane_normal_path_symmetric ell h)
    exact plane_kernel_of_binary_component ell hunit (ell j) hj0
      (plane_component_line_binary ell hunit j hsmall)

theorem plane_observation_of_nonzero_kernel {ι : Type*} (ell : ι → Vector3)
    (hkernel : ∃ Q : Tensor3, IsSTF Q ∧ Q ≠ 0 ∧
      ∀ j, planeReadout Q (ell j) = 0) :
    ¬ Function.Injective (planeObservation ell) := by
  obtain ⟨Q, hSTF, hQ, hzero⟩ := hkernel
  let q : stfSubspace := ⟨Q, hSTF⟩
  have hq0 : q ≠ 0 := by
    intro h
    exact hQ (congrArg Subtype.val h)
  have hobs : planeObservation ell q = 0 := by
    funext j
    exact hzero j
  intro hinj
  exact hq0 (hinj (hobs.trans (map_zero (planeObservation ell)).symm))

theorem plane_observation_disconnected_not_injective {ι : Type*}
    (ell : ι → Vector3) (hunit : ∀ j, ell j ⬝ᵥ ell j = 1)
    {i j : ι} (hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    ¬ Function.Injective (planeObservation ell) :=
  plane_observation_of_nonzero_kernel ell
    (plane_kernel_disconnected_noninjective ell hunit hij)

/-- For a nonempty family of unit normals, complete plane readings recover
every STF tensor exactly when the normals span three-space and their
nonorthogonality graph is connected. This is the injectivity part of
Theorem 3.1; its exact kernel dimension formula is still separate. -/
theorem plane_observation_injective_iff_connected_full_span {ι : Type*}
    (ell : ι → Vector3) (hunit : ∀ j, ell j ⬝ᵥ ell j = 1) (i : ι) :
    Function.Injective (planeObservation ell) ↔
      Submodule.span ℝ (Set.range ell) = ⊤ ∧
      ∀ j, Relation.ReflTransGen (planeNormalAdjacent ell) i j := by
  constructor
  · intro hinj
    constructor
    · by_contra hproper
      exact plane_observation_proper_span_not_injective ell hunit hproper hinj
    · intro j
      by_contra hdisconnected
      exact plane_observation_disconnected_not_injective ell hunit hdisconnected hinj
  · rintro ⟨hspan, hconnected⟩
    exact plane_observation_connected_full_span_injective ell i hconnected hspan

/-- Symmetry removes cross terms between the sampled span and its orthogonal
complement for every invisible tensor. This is one block-decomposition step
needed for the remaining dimension count. -/
theorem plane_kernel_sampled_complement_cross_zero {ι : Type*}
    (ell : ι → Vector3) (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0)
    (w : Vector3) (horth : ∀ j, w ⬝ᵥ ell j = 0)
    (v : Vector3) (hv : v ∈ Submodule.span ℝ (Set.range ell)) :
    v ⬝ᵥ (Q *ᵥ w) = 0 := by
  have hgen (j : ι) : ell j ⬝ᵥ (Q *ᵥ w) = 0 := by
    have hcomm : ell j ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ (Q *ᵥ ell j) :=
      (show Q.IsSymm from hsym).dotProduct_mulVec_comm
    rw [hcomm, (plane_readout_zero_iff Q (ell j)).mp (hzero j),
      dotProduct_smul, horth j]
    simp
  induction hv using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact hgen j
  | zero => simp
  | add x y hx hy hxp hyp => simp [hxp, hyp]
  | smul a x hx hxp => simp [smul_dotProduct, hxp]

/-- The unused sampled directions are invariant under any invisible
symmetric tensor; this is the operator-level form of cross-block vanishing. -/
theorem plane_kernel_complement_invariant {ι : Type*}
    (ell : ι → Vector3) (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0)
    (w : Vector3) (horth : ∀ j, w ⬝ᵥ ell j = 0) :
    ∀ j, (Q *ᵥ w) ⬝ᵥ ell j = 0 := by
  intro j
  have h := plane_kernel_sampled_complement_cross_zero ell Q hsym hzero w
    horth (ell j) (Submodule.subset_span (Set.mem_range_self j))
  rwa [dotProduct_comm] at h

/-- Connectedness in the normal graph is an equivalence relation. -/
def planeComponentSetoid {ι : Type*} (ell : ι → Vector3) : Setoid ι where
  r i j := Relation.ReflTransGen (planeNormalAdjacent ell) i j
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
    fun h => plane_normal_path_symmetric ell h,
    fun hij hjk => hij.trans hjk⟩

noncomputable instance planeComponentFintype {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) : Fintype (Quotient (planeComponentSetoid ell)) :=
  Fintype.ofFinite _

/-- The number of graph components for a finite sample, as used in the
manuscript's still-open dimension formula. -/
noncomputable def planeComponentCount {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) : ℕ := by
  classical
  exact Fintype.card (Quotient (planeComponentSetoid ell))

theorem plane_component_count_pos {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (i : ι) : 0 < planeComponentCount ell := by
  classical
  unfold planeComponentCount
  exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ i⟩

/-- The span attached to a graph component does not depend on its chosen
representative. -/
theorem plane_component_span_eq_of_path {ι : Type*} (ell : ι → Vector3)
    {i j : ι} (hij : Relation.ReflTransGen (planeNormalAdjacent ell) i j) :
    planeComponentSpan ell i = planeComponentSpan ell j := by
  unfold planeComponentSpan
  congr 1
  ext v
  constructor
  · rintro ⟨⟨k, hik⟩, rfl⟩
    exact ⟨⟨k, (plane_normal_path_symmetric ell hij).trans hik⟩, rfl⟩
  · rintro ⟨⟨k, hjk⟩, rfl⟩
    exact ⟨⟨k, hij.trans hjk⟩, rfl⟩

/-- The normal span indexed by a graph component rather than a chosen
normal. -/
def planeComponentSpace {ι : Type*} (ell : ι → Vector3)
    (q : Quotient (planeComponentSetoid ell)) : Submodule ℝ Vector3 :=
  Quotient.liftOn q (planeComponentSpan ell)
    (fun _ _ h => plane_component_span_eq_of_path ell h)

theorem plane_component_space_mk {ι : Type*} (ell : ι → Vector3) (i : ι) :
    planeComponentSpace ell (Quotient.mk (planeComponentSetoid ell) i) =
      planeComponentSpan ell i := rfl

/-- Different indexed component spaces are pairwise orthogonal. -/
theorem plane_component_spaces_orthogonal {ι : Type*} (ell : ι → Vector3)
    {p q : Quotient (planeComponentSetoid ell)} (hpq : p ≠ q)
    (v w : Vector3) (hv : v ∈ planeComponentSpace ell p)
    (hw : w ∈ planeComponentSpace ell q) :
    v ⬝ᵥ w = 0 := by
  induction p using Quotient.inductionOn with
  | _ i =>
    induction q using Quotient.inductionOn with
    | _ j =>
      have hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) i j := by
        intro h
        exact hpq (Quotient.sound h)
      exact plane_distinct_component_spans_orthogonal ell hij v w hv hw

/-- Representatives of distinct graph components have zero dot product. -/
theorem plane_component_representatives_orthogonal {ι : Type*}
    (ell : ι → Vector3) {p q : Quotient (planeComponentSetoid ell)}
    (hpq : p ≠ q) : ell p.out ⬝ᵥ ell q.out = 0 := by
  have hij : ¬ Relation.ReflTransGen (planeNormalAdjacent ell) p.out q.out := by
    intro h
    exact hpq (Quotient.out_equiv_out.mp h)
  exact plane_distinct_components_orthogonal ell
    Relation.ReflTransGen.refl Relation.ReflTransGen.refl hij

/-- Choosing one unit normal from each distinct graph component gives a
linearly independent family. -/
theorem plane_component_representatives_linearIndependent {ι : Type*}
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    LinearIndependent ℝ
      (fun q : Quotient (planeComponentSetoid ell) => ell q.out) := by
  classical
  let e : Vector3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let v : Quotient (planeComponentSetoid ell) → EuclideanSpace ℝ (Fin 3) :=
    fun q => e (ell q.out)
  have hv0 (q : Quotient (planeComponentSetoid ell)) : v q ≠ 0 := by
    intro hz
    have hsrc : ell q.out = 0 := e.injective (by simpa [v] using hz)
    have hu := hunit q.out
    simp [hsrc] at hu
  have horth : Pairwise (fun p q => ⟪v p, v q⟫_ℝ = 0) := by
    intro p q hpq
    have hdot := plane_component_representatives_orthogonal ell hpq
    rw [dotProduct_comm] at hdot
    simpa [v, e, EuclideanSpace.inner_eq_star_dotProduct] using hdot
  have hli : LinearIndependent ℝ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hv0 horth
  apply LinearIndependent.of_comp e.toLinearMap
  change LinearIndependent ℝ v
  exact hli

/-- The number of components cannot exceed the dimension of the span of
the sampled normals. -/
theorem plane_component_count_le_span_finrank {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    planeComponentCount ell ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range ell)) := by
  classical
  let U := Submodule.span ℝ (Set.range ell)
  let f : Quotient (planeComponentSetoid ell) → U :=
    fun q => ⟨ell q.out, Submodule.subset_span (Set.mem_range_self q.out)⟩
  have hli : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp U.subtype
    change LinearIndependent ℝ
      (fun q : Quotient (planeComponentSetoid ell) => ell q.out)
    exact plane_component_representatives_linearIndependent ell hunit
  simpa [planeComponentCount] using hli.fintype_card_le_finrank

/-- A family of unit normals in three-space has at most three graph
components. -/
theorem plane_component_count_le_three {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    planeComponentCount ell ≤ 3 := by
  calc
    planeComponentCount ell ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range ell)) :=
      plane_component_count_le_span_finrank ell hunit
    _ ≤ Module.finrank ℝ Vector3 := by
      simpa using Submodule.finrank_mono
        (le_top : Submodule.span ℝ (Set.range ell) ≤ ⊤)
    _ = 3 := by simp [Vector3]

/-- The component spaces together span exactly the observed normal span. -/
theorem plane_component_spaces_iSup_eq_span {ι : Type*}
    (ell : ι → Vector3) :
    (⨆ q : Quotient (planeComponentSetoid ell), planeComponentSpace ell q) =
      Submodule.span ℝ (Set.range ell) := by
  apply le_antisymm
  · apply iSup_le
    intro q
    induction q using Quotient.inductionOn with
    | _ i =>
      rw [plane_component_space_mk]
      apply Submodule.span_le.mpr
      rintro v ⟨⟨j, _⟩, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self j)
  · apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem
      (Quotient.mk (planeComponentSetoid ell) j)
      (plane_component_self_mem ell j)

/-- Coordinate vectors as Euclidean vectors, used to state orthogonal
component decomposition in Mathlib's inner-product-space API. -/
noncomputable def planeVectorEuclideanEquiv :
    Vector3 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- A coordinate tensor acting on Euclidean vectors through the exact
linear equivalence with three-component coordinate vectors. -/
noncomputable def planeTensorEuclideanAction (Q : Tensor3) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  planeVectorEuclideanEquiv.toLinearMap.comp
    (Q.mulVecLin.comp planeVectorEuclideanEquiv.symm.toLinearMap)

/-- The exact linear equivalence between coordinate matrices and Euclidean
endomorphisms. -/
noncomputable def planeTensorEuclideanEquiv :
    Tensor3 ≃ₗ[ℝ] Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (Matrix.toLinAlgEquiv' : Tensor3 ≃ₐ[ℝ] Module.End ℝ Vector3).toLinearEquiv.trans
    planeVectorEuclideanEquiv.conj

theorem plane_tensor_euclidean_equiv_apply (Q : Tensor3) :
    planeTensorEuclideanEquiv Q = planeTensorEuclideanAction Q := by
  ext v
  simp [planeTensorEuclideanEquiv, planeTensorEuclideanAction,
    LinearEquiv.conj_apply_apply, Matrix.toLinAlgEquiv'_apply]

theorem plane_tensor_euclidean_action_apply (Q : Tensor3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    planeTensorEuclideanAction Q v =
      planeVectorEuclideanEquiv
        (Q *ᵥ planeVectorEuclideanEquiv.symm v) := rfl

theorem plane_tensor_euclidean_action_eq_toEuclideanLin (Q : Tensor3) :
    planeTensorEuclideanAction Q = Matrix.toEuclideanLin Q := by
  rfl

/-- Matrix symmetry is self-adjointness of the corresponding Euclidean
linear action. -/
theorem plane_tensor_euclidean_action_symmetric (Q : Tensor3)
    (hsym : Q.transpose = Q) :
    (planeTensorEuclideanAction Q).IsSymmetric := by
  intro x y
  have hcomm : (planeVectorEuclideanEquiv.symm x) ⬝ᵥ
      (Q *ᵥ planeVectorEuclideanEquiv.symm y) =
      (planeVectorEuclideanEquiv.symm y) ⬝ᵥ
        (Q *ᵥ planeVectorEuclideanEquiv.symm x) :=
    (show Q.IsSymm from hsym).dotProduct_mulVec_comm
  rw [dotProduct_comm] at hcomm
  have hx : planeVectorEuclideanEquiv.symm x = x.ofLp := rfl
  have hy : planeVectorEuclideanEquiv.symm y = y.ofLp := rfl
  rw [hx, hy] at hcomm
  have hrecon (v : Vector3) : (planeVectorEuclideanEquiv v).ofLp = v := by
    change planeVectorEuclideanEquiv.symm (planeVectorEuclideanEquiv v) = v
    exact planeVectorEuclideanEquiv.symm_apply_apply v
  simpa [plane_tensor_euclidean_action_apply, hx, hy,
    EuclideanSpace.inner_eq_star_dotProduct, hrecon]
    using hcomm.symm

theorem plane_tensor_euclidean_action_symmetric_iff (Q : Tensor3) :
    (planeTensorEuclideanAction Q).IsSymmetric ↔ Q.transpose = Q := by
  rw [plane_tensor_euclidean_action_eq_toEuclideanLin]
  exact (Matrix.isSymmetric_toEuclideanLin_iff).trans
    Matrix.isHermitian_iff_isSymm

/-- Changing from coordinate vectors to Euclidean vectors preserves the
matrix trace exactly. -/
theorem plane_tensor_euclidean_action_trace (Q : Tensor3) :
    (planeTensorEuclideanAction Q).trace ℝ _ = Q.trace := by
  calc
    (planeTensorEuclideanAction Q).trace ℝ _ =
        (planeVectorEuclideanEquiv.conj Q.toLin').trace ℝ _ := by
      rfl
    _ = Q.toLin'.trace ℝ _ :=
      LinearMap.trace_conj' Q.toLin' planeVectorEuclideanEquiv
    _ = Q.trace := Matrix.trace_toLin'_eq Q

/-- Self-adjoint real linear operators on an inner-product space form a
linear subspace. -/
def planeSymmetricEndomorphisms (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Submodule ℝ (Module.End ℝ E) where
  carrier := {f | f.IsSymmetric}
  zero_mem' := LinearMap.IsSymmetric.zero
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    exact hf.smul (by simp)

/-- Orthonormal coordinates identify self-adjoint operators with symmetric
real matrices, including spaces of dimension zero. -/
noncomputable def planeSymmetricEndomorphismMatrixEquiv (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    planeSymmetricEndomorphisms E ≃ₗ[ℝ]
      symmetricMatrixSubspace (Fin (Module.finrank ℝ E)) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let e := (LinearMap.toMatrixAlgEquiv b.toBasis).toLinearEquiv
  have hsym (f : Module.End ℝ E) :
      f ∈ planeSymmetricEndomorphisms E ↔
        e f ∈ symmetricMatrixSubspace (Fin (Module.finrank ℝ E)) := by
    change f.IsSymmetric ↔ (f.toMatrix b.toBasis b.toBasis).IsSymm
    rw [← Matrix.isHermitian_iff_isSymm,
      LinearMap.isHermitian_toMatrix_iff]
  refine e.ofSubmodules (planeSymmetricEndomorphisms E)
    (symmetricMatrixSubspace (Fin (Module.finrank ℝ E))) ?_
  apply Submodule.ext
  intro A
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (hsym f).mp hf
  · intro hA
    exact ⟨e.symm A, (hsym (e.symm A)).mpr (by simpa using hA), by simp⟩

/-- Orthonormal matrix coordinates preserve the trace of a self-adjoint
operator. -/
theorem plane_symmetric_endomorphism_matrix_trace (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : planeSymmetricEndomorphisms E) :
    f.val.trace ℝ E = (planeSymmetricEndomorphismMatrixEquiv E f).val.trace := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis f.val]
  rfl

noncomputable def planeComponentEuclideanSpace {ι : Type*}
    (ell : ι → Vector3) (q : Quotient (planeComponentSetoid ell)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (planeComponentSpace ell q).map planeVectorEuclideanEquiv.toLinearMap

/-- The graph-component spaces form an orthogonal and hence independent
family after the exact coordinate equivalence. -/
theorem plane_component_euclidean_spaces_orthogonal {ι : Type*}
    (ell : ι → Vector3) :
    OrthogonalFamily ℝ (fun q => planeComponentEuclideanSpace ell q)
      (fun q => (planeComponentEuclideanSpace ell q).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro p q hpq v hv w hw
  change v ∈ (planeComponentSpace ell p).map
    planeVectorEuclideanEquiv.toLinearMap at hv
  change w ∈ (planeComponentSpace ell q).map
    planeVectorEuclideanEquiv.toLinearMap at hw
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨y, hy, rfl⟩ := hw
  have hdot := plane_component_spaces_orthogonal ell hpq x y hx hy
  simpa [planeVectorEuclideanEquiv, EuclideanSpace.inner_eq_star_dotProduct]
    using hdot

theorem plane_component_euclidean_spaces_independent {ι : Type*}
    (ell : ι → Vector3) :
    iSupIndep (planeComponentEuclideanSpace ell) :=
  (plane_component_euclidean_spaces_orthogonal ell).independent

/-- The dimension of the span of the mutually orthogonal component spaces
is the sum of their individual dimensions. -/
noncomputable def planeComponentEuclideanFinrankSum {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) : ℕ := by
  classical
  exact ∑ q : Quotient (planeComponentSetoid ell),
    Module.finrank ℝ (planeComponentEuclideanSpace ell q)

theorem plane_component_euclidean_finrank_sum {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    Module.finrank ℝ
      (↥(⨆ q : Quotient (planeComponentSetoid ell),
        planeComponentEuclideanSpace ell q)) =
      planeComponentEuclideanFinrankSum ell := by
  classical
  let V := planeComponentEuclideanSpace ell
  let L := DirectSum.coeLinearMap V
  have hlin : Function.Injective L := by
    change Function.Injective (DirectSum.coeLinearMap V)
    exact (plane_component_euclidean_spaces_independent ell).dfinsupp_lsum_injective
  calc
    Module.finrank ℝ (↥(⨆ q : Quotient (planeComponentSetoid ell), V q)) =
        Module.finrank ℝ (LinearMap.range L) := by
      rw [DirectSum.range_coeLinearMap]
    _ = Module.finrank ℝ
        (DirectSum (Quotient (planeComponentSetoid ell)) (fun q => ↥(V q))) :=
      (LinearEquiv.ofInjective L hlin).finrank_eq.symm
    _ = planeComponentEuclideanFinrankSum ell := by
      simp [planeComponentEuclideanFinrankSum, V]

/-- The Euclidean form of the sampled normal span. -/
noncomputable def planeSampledEuclideanSpan {ι : Type*} (ell : ι → Vector3) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (Set.range (fun i => planeVectorEuclideanEquiv (ell i)))

theorem plane_sampled_euclidean_span_eq_map {ι : Type*} (ell : ι → Vector3) :
    planeSampledEuclideanSpan ell =
      (Submodule.span ℝ (Set.range ell)).map
        planeVectorEuclideanEquiv.toLinearMap := by
  rw [planeSampledEuclideanSpan, Submodule.map_span]
  congr 1
  ext x
  simp [Set.mem_range, Set.mem_image]

/-- An invisible symmetric tensor preserves the unused Euclidean directions.
This permits its complement action to be expressed in orthonormal matrix
coordinates. -/
theorem plane_kernel_euclidean_complement_invariant {ι : Type*}
    (ell : ι → Vector3) (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0)
    (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ (planeSampledEuclideanSpan ell)ᗮ) :
    planeTensorEuclideanAction Q v ∈ (planeSampledEuclideanSpan ell)ᗮ := by
  have horth (j : ι) :
      planeVectorEuclideanEquiv.symm v ⬝ᵥ ell j = 0 := by
    have hj := (planeSampledEuclideanSpan ell).inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self j)) hv
    have hvec : planeVectorEuclideanEquiv.symm v = v.ofLp := rfl
    change v.ofLp ⬝ᵥ ell j = 0
    simpa [planeVectorEuclideanEquiv,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hj
  have hnormal (j : ι) :
      ⟪planeVectorEuclideanEquiv (ell j),
        planeTensorEuclideanAction Q v⟫_ℝ = 0 := by
    have hj := plane_kernel_complement_invariant ell Q hsym hzero
      (planeVectorEuclideanEquiv.symm v) horth j
    have hvec : planeVectorEuclideanEquiv.symm v = v.ofLp := rfl
    simpa [plane_tensor_euclidean_action_apply, planeVectorEuclideanEquiv,
      hvec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      using hj
  apply (planeSampledEuclideanSpan ell).mem_orthogonal _ |>.2
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact hnormal j
  | zero => simp
  | add x y hx hy hxp hyp =>
      rw [inner_add_left, hxp, hyp, add_zero]
  | smul a x hx hxp =>
      rw [real_inner_smul_left, hxp, mul_zero]

/-- The restriction of an invisible STF tensor to unused directions is a
self-adjoint operator, ready for the symmetric-matrix coordinate equivalence. -/
theorem plane_kernel_complement_restriction_symmetric {ι : Type*}
    (ell : ι → Vector3) (Q : Tensor3) (hsym : Q.transpose = Q)
    (hzero : ∀ j, planeReadout Q (ell j) = 0) :
    ((planeTensorEuclideanAction Q).restrict
      (plane_kernel_euclidean_complement_invariant ell Q hsym hzero)).IsSymmetric :=
  (plane_tensor_euclidean_action_symmetric Q hsym).restrict_invariant
    (plane_kernel_euclidean_complement_invariant ell Q hsym hzero)

/-- A tensor in the observation kernel has zero reading at every sampled
normal. -/
theorem plane_kernel_readout_zero {ι : Type*} (ell : ι → Vector3)
    (Q : LinearMap.ker (planeObservation ell)) (j : ι) :
    planeReadout Q.val.val (ell j) = 0 := by
  have h := congrFun Q.property j
  simpa [planeObservation] using h

/-- Extract the scalar eigenvalue on each connected component as a linear
function of the invisible STF tensor. -/
noncomputable def planeKernelComponentScalars {ι : Type*} (ell : ι → Vector3) :
    LinearMap.ker (planeObservation ell) →ₗ[ℝ]
      (Quotient (planeComponentSetoid ell) → ℝ) where
  toFun Q q := apsidalReadout Q.val.val (ell q.out)
  map_add' := by
    intro A B
    funext q
    simp [apsidalReadout, Matrix.add_mulVec, dotProduct_add]
  map_smul' := by
    intro c A
    funext q
    simp [apsidalReadout, Matrix.smul_mulVec, dotProduct_smul]

/-- The unused-space action of an invisible STF tensor, with symmetry carried
as part of the codomain. -/
noncomputable def planeKernelComplementAction {ι : Type*}
    (ell : ι → Vector3) :
    LinearMap.ker (planeObservation ell) →ₗ[ℝ]
      planeSymmetricEndomorphisms ((planeSampledEuclideanSpan ell)ᗮ) where
  toFun Q := by
    let A := Q.val.val
    have hsym : A.transpose = A := Q.val.property.1
    have hzero : ∀ j, planeReadout A (ell j) = 0 :=
      plane_kernel_readout_zero ell Q
    exact ⟨(planeTensorEuclideanAction A).restrict
      (plane_kernel_euclidean_complement_invariant ell A hsym hzero),
      plane_kernel_complement_restriction_symmetric ell A hsym hzero⟩
  map_add' := by
    intro A B
    apply Subtype.ext
    ext v
    simp only [LinearMap.coe_add, Pi.add_apply, Submodule.coe_add,
      LinearMap.restrict_apply]
    simp [← plane_tensor_euclidean_equiv_apply]
  map_smul' := by
    intro c A
    apply Subtype.ext
    ext v
    simp only [LinearMap.coe_smul, Pi.smul_apply, Submodule.coe_smul,
      LinearMap.restrict_apply]
    simp [← plane_tensor_euclidean_equiv_apply]

/-- Orthonormal coordinates of the unused-space action, linear in the
invisible tensor. -/
noncomputable def planeKernelComplementMatrix {ι : Type*}
    (ell : ι → Vector3) :
    LinearMap.ker (planeObservation ell) →ₗ[ℝ]
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)) :=
  (planeSymmetricEndomorphismMatrixEquiv
    ((planeSampledEuclideanSpan ell)ᗮ)).toLinearMap.comp
      (planeKernelComplementAction ell)

/-- The forward map from an actually invisible STF tensor to its component
eigenvalues and its symmetric unused-space matrix. -/
noncomputable def planeKernelBlockParameters {ι : Type*} (ell : ι → Vector3) :
    LinearMap.ker (planeObservation ell) →ₗ[ℝ]
      ((Quotient (planeComponentSetoid ell) → ℝ) ×
        symmetricMatrixSubspace
          (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :=
  (planeKernelComponentScalars ell).prod (planeKernelComplementMatrix ell)

/-- On a sampled graph-component block, the actual invisible tensor acts by
the scalar extracted by the forward parameter map. -/
theorem plane_kernel_component_euclidean_action {ι : Type*}
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell))
    (q : Quotient (planeComponentSetoid ell))
    (v : EuclideanSpace ℝ (Fin 3))
    (hv : v ∈ planeComponentEuclideanSpace ell q) :
    planeTensorEuclideanAction Q.val.val v =
      (planeKernelComponentScalars ell Q q) • v := by
  obtain ⟨x, hx, rfl⟩ := hv
  have hq : Quotient.mk (planeComponentSetoid ell) q.out = q :=
    Quotient.out_eq q
  have hx' : x ∈ planeComponentSpan ell q.out := by
    rw [← hq, plane_component_space_mk] at hx
    exact hx
  have hscalar := plane_kernel_component_scalar ell Q.val.val
    Q.val.property.1 (plane_kernel_readout_zero ell Q) q.out x hx'
  rw [plane_tensor_euclidean_action_apply]
  change planeVectorEuclideanEquiv (Q.val.val *ᵥ x) =
    (apsidalReadout Q.val.val (ell q.out)) • planeVectorEuclideanEquiv x
  rw [hscalar, map_smul]

/-- The indexed component spaces exhaust the sampled span in Euclidean
coordinates. -/
theorem plane_component_euclidean_spaces_iSup_eq_span {ι : Type*}
    (ell : ι → Vector3) :
    (⨆ q : Quotient (planeComponentSetoid ell),
      planeComponentEuclideanSpace ell q) = planeSampledEuclideanSpan ell := by
  rw [plane_sampled_euclidean_span_eq_map]
  simp only [planeComponentEuclideanSpace, ← Submodule.map_iSup,
    plane_component_spaces_iSup_eq_span]

/-- The component-block dimensions add up to the dimension $r$ of the
sampled normal span. -/
theorem plane_component_finrank_sum_eq_sampled_rank {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    planeComponentEuclideanFinrankSum ell =
      Module.finrank ℝ (Submodule.span ℝ (Set.range ell)) := by
  rw [← plane_component_euclidean_finrank_sum ell,
    plane_component_euclidean_spaces_iSup_eq_span,
    plane_sampled_euclidean_span_eq_map]
  exact planeVectorEuclideanEquiv.finrank_map_eq _

/-- The sampled rank and its orthogonal-complement dimension sum to three. -/
theorem plane_sampled_rank_add_complement_rank {ι : Type*}
    (ell : ι → Vector3) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range ell)) +
      Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ = 3 := by
  have hdim := (planeSampledEuclideanSpan ell).finrank_add_finrank_orthogonal
  rw [plane_sampled_euclidean_span_eq_map,
    planeVectorEuclideanEquiv.finrank_map_eq] at hdim
  rw [plane_sampled_euclidean_span_eq_map]
  simpa using hdim

/-- One block for each graph component, plus the orthogonal complement. -/
noncomputable def planeBlockSpace {ι : Type*} (ell : ι → Vector3) :
    Sum (Quotient (planeComponentSetoid ell)) Unit →
      Submodule ℝ (EuclideanSpace ℝ (Fin 3))
  | .inl q => planeComponentEuclideanSpace ell q
  | .inr _ => (planeSampledEuclideanSpan ell)ᗮ

theorem plane_block_spaces_orthogonal {ι : Type*} (ell : ι → Vector3) :
    OrthogonalFamily ℝ (fun b => planeBlockSpace ell b)
      (fun b => (planeBlockSpace ell b).subtypeₗᵢ) := by
  apply OrthogonalFamily.of_pairwise
  intro a b hab v hv w hw
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      have hpq : p ≠ q := fun h => hab (congrArg Sum.inl h)
      exact (plane_component_euclidean_spaces_orthogonal ell).pairwise hpq hv w hw
    | inr u =>
      have hvU : v ∈ planeSampledEuclideanSpan ell := by
        rw [← plane_component_euclidean_spaces_iSup_eq_span]
        exact Submodule.mem_iSup_of_mem p hv
      have h := (planeSampledEuclideanSpan ell).inner_right_of_mem_orthogonal hvU hw
      simpa only [real_inner_comm] using h
  | inr u =>
    cases b with
    | inl q =>
      have hwU : w ∈ planeSampledEuclideanSpan ell := by
        rw [← plane_component_euclidean_spaces_iSup_eq_span]
        exact Submodule.mem_iSup_of_mem q hw
      exact (planeSampledEuclideanSpan ell).inner_right_of_mem_orthogonal hwU hv
    | inr z =>
      cases u
      cases z
      exact False.elim (hab rfl)

theorem plane_block_spaces_iSup_eq_top {ι : Type*} (ell : ι → Vector3) :
    (⨆ b : Sum (Quotient (planeComponentSetoid ell)) Unit,
      planeBlockSpace ell b) = ⊤ := by
  rw [iSup_sum]
  have hleft : (⨆ q : Quotient (planeComponentSetoid ell),
      planeBlockSpace ell (.inl q)) = planeSampledEuclideanSpan ell :=
    plane_component_euclidean_spaces_iSup_eq_span ell
  have hright : (⨆ u : Unit, planeBlockSpace ell (.inr u)) =
      (planeSampledEuclideanSpan ell)ᗮ := by simp [planeBlockSpace]
  rw [hleft, hright]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- The sampled component blocks and unused-direction block form an exact
direct-sum decomposition of three-space. -/
theorem plane_block_spaces_isInternal {ι : Type*}
    (ell : ι → Vector3)
    [DecidableEq (Sum (Quotient (planeComponentSetoid ell)) Unit)] :
    DirectSum.IsInternal (planeBlockSpace ell) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (plane_block_spaces_orthogonal ell).independent
    (plane_block_spaces_iSup_eq_top ell)

/-- Every orthogonal block is invariant under an invisible tensor. -/
theorem plane_kernel_block_invariant {ι : Type*}
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
    Set.MapsTo (planeTensorEuclideanAction Q.val.val)
      (planeBlockSpace ell b) (planeBlockSpace ell b) := by
  intro v hv
  cases b with
  | inl q =>
      have hs := plane_kernel_component_euclidean_action ell Q q v hv
      rw [hs]
      exact (planeBlockSpace ell (.inl q)).smul_mem _ hv
  | inr u =>
      exact plane_kernel_euclidean_complement_invariant ell Q.val.val
        Q.val.property.1 (plane_kernel_readout_zero ell Q) v hv

/-- The actual tensor trace splits across the orthogonal sampled-component
blocks and the unused-direction block. -/
theorem plane_kernel_action_trace_block_sum {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell)) :
    (planeTensorEuclideanAction Q.val.val).trace ℝ _ =
      ∑ b : Sum (Quotient (planeComponentSetoid ell)) Unit,
        ((planeTensorEuclideanAction Q.val.val).restrict
          (plane_kernel_block_invariant ell Q b)).trace ℝ (planeBlockSpace ell b) := by
  classical
  exact LinearMap.trace_eq_sum_trace_restrict
    (plane_block_spaces_isInternal ell) (plane_kernel_block_invariant ell Q)

/-- Each sampled component contributes its width times its scalar action to
the actual trace. -/
theorem plane_kernel_component_restrict_trace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell))
    (q : Quotient (planeComponentSetoid ell)) :
    ((planeTensorEuclideanAction Q.val.val).restrict
      (plane_kernel_block_invariant ell Q (.inl q))).trace ℝ _ =
      (Module.finrank ℝ (planeComponentEuclideanSpace ell q) : ℝ) *
        planeKernelComponentScalars ell Q q := by
  have heq : (planeTensorEuclideanAction Q.val.val).restrict
      (plane_kernel_block_invariant ell Q (.inl q)) =
      (planeKernelComponentScalars ell Q q) •
        (LinearMap.id : Module.End ℝ (planeComponentEuclideanSpace ell q)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change planeTensorEuclideanAction Q.val.val v =
      (planeKernelComponentScalars ell Q q) • v
    exact plane_kernel_component_euclidean_action ell Q q v v.property
  rw [heq]
  change (LinearMap.trace ℝ (planeComponentEuclideanSpace ell q))
      ((planeKernelComponentScalars ell Q q) • LinearMap.id) = _
  simp [LinearMap.trace_id, mul_comm, smul_eq_mul]

/-- The unused block contributes exactly the trace of its orthonormal
symmetric-matrix coordinates. -/
theorem plane_kernel_complement_restrict_trace {ι : Type*}
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell)) :
    ((planeTensorEuclideanAction Q.val.val).restrict
      (plane_kernel_block_invariant ell Q (.inr ()))).trace ℝ _ =
      (planeKernelComplementMatrix ell Q).val.trace := by
  change (planeKernelComplementAction ell Q).val.trace ℝ _ =
    ((planeSymmetricEndomorphismMatrixEquiv
      ((planeSampledEuclideanSpan ell)ᗮ))
      (planeKernelComplementAction ell Q)).val.trace
  exact plane_symmetric_endomorphism_matrix_trace _ _

/-- The forward block parameters determine an invisible STF tensor uniquely.
This is the injective half of the actual-kernel parameterization. -/
theorem plane_kernel_block_parameters_injective {ι : Type*}
    (ell : ι → Vector3) :
    Function.Injective (planeKernelBlockParameters ell) := by
  classical
  have zero_of_parameters (Q : LinearMap.ker (planeObservation ell))
      (hparam : planeKernelBlockParameters ell Q = 0) : Q = 0 := by
    have hscalars : planeKernelComponentScalars ell Q = 0 := by
      have h := congrArg Prod.fst hparam
      simpa [planeKernelBlockParameters] using h
    have hmatrix : planeKernelComplementMatrix ell Q = 0 := by
      have h := congrArg Prod.snd hparam
      simpa [planeKernelBlockParameters] using h
    have hcomplement : planeKernelComplementAction ell Q = 0 := by
      apply (planeSymmetricEndomorphismMatrixEquiv
        ((planeSampledEuclideanSpan ell)ᗮ)).injective
      simpa [planeKernelComplementMatrix] using hmatrix
    let L := planeTensorEuclideanAction Q.val.val
    have hblocks (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
        planeBlockSpace ell b ≤ LinearMap.ker L := by
      cases b with
      | inl q =>
          intro v hv
          have hscalar := plane_kernel_component_euclidean_action ell Q q v hv
          have hq : planeKernelComponentScalars ell Q q = 0 := by
            simpa using congrFun hscalars q
          simpa [LinearMap.mem_ker, L, planeBlockSpace, hq] using hscalar
      | inr u =>
          intro v hv
          have heval : (planeKernelComplementAction ell Q).val
              ⟨v, hv⟩ = 0 := by
            rw [hcomplement]
            rfl
          have hval := congrArg Subtype.val heval
          simpa [LinearMap.mem_ker, planeKernelComplementAction,
            planeBlockSpace, L] using hval
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
        LinearMap.ker L := by
      rw [← plane_block_spaces_iSup_eq_top ell]
      exact iSup_le hblocks
    have hL : L = 0 := by
      apply LinearMap.ext
      intro v
      have hv := htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ _))
      exact LinearMap.mem_ker.mp hv
    have hQ : Q.val.val = 0 := by
      apply planeTensorEuclideanEquiv.injective
      simpa [plane_tensor_euclidean_equiv_apply,
        planeTensorEuclideanAction, L] using hL
    exact Subtype.ext (Subtype.ext hQ)
  intro A B h
  have hzero : planeKernelBlockParameters ell (A - B) = 0 := by
    calc
      planeKernelBlockParameters ell (A - B) =
          planeKernelBlockParameters ell A - planeKernelBlockParameters ell B :=
        (planeKernelBlockParameters ell).map_sub A B
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp (zero_of_parameters (A - B) hzero)

/-- The component block widths and unused orthogonal directions together
account for all three spatial dimensions. -/
theorem plane_component_widths_add_unused_eq_three {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    planeComponentEuclideanFinrankSum ell +
      Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ = 3 := by
  rw [plane_component_finrank_sum_eq_sampled_rank]
  exact plane_sampled_rank_add_complement_rank ell

/-- Every component block contains its unit representative and therefore
has positive dimension. -/
theorem plane_component_euclidean_finrank_pos {ι : Type*}
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (q : Quotient (planeComponentSetoid ell)) :
    0 < Module.finrank ℝ (planeComponentEuclideanSpace ell q) := by
  induction q using Quotient.inductionOn with
  | _ i =>
    have hi0 : ell i ≠ 0 := by
      intro hz
      have hu := hunit i
      simp [hz] at hu
    have hmem : planeVectorEuclideanEquiv (ell i) ∈
        planeComponentEuclideanSpace ell
          (Quotient.mk (planeComponentSetoid ell) i) := by
      change planeVectorEuclideanEquiv (ell i) ∈
        (planeComponentSpan ell i).map planeVectorEuclideanEquiv.toLinearMap
      exact ⟨ell i, plane_component_self_mem ell i, rfl⟩
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨planeVectorEuclideanEquiv (ell i), hmem⟩,
      fun hz => hi0 (planeVectorEuclideanEquiv.injective
        (by simpa using congrArg Subtype.val hz))⟩

/-- The exact trace functional on the formal component and complement
operator parameters for this normal family. -/
noncomputable def planeKernelParameterTrace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    ((Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) →ₗ[ℝ] ℝ := by
  classical
  exact planeBlockParameterTrace
    (fun q => (Module.finrank ℝ (planeComponentEuclideanSpace ell q) : ℝ))
    (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)

/-- The forward block parameters of every actually invisible STF tensor obey
the single weighted trace equation. -/
theorem plane_kernel_block_parameters_trace_zero {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (Q : LinearMap.ker (planeObservation ell)) :
    planeKernelParameterTrace ell (planeKernelBlockParameters ell Q) = 0 := by
  classical
  have htrace : (planeTensorEuclideanAction Q.val.val).trace ℝ _ = 0 := by
    rw [plane_tensor_euclidean_action_trace]
    exact Q.val.property.2
  rw [plane_kernel_action_trace_block_sum ell Q] at htrace
  simp only [Fintype.sum_sum_type, Fintype.sum_unique] at htrace
  simp_rw [plane_kernel_component_restrict_trace] at htrace
  rw [plane_kernel_complement_restrict_trace] at htrace
  simpa [planeKernelParameterTrace, planeBlockParameterTrace,
    planeKernelBlockParameters] using htrace

/-- The actual plane-observation kernel embeds linearly into the trace-zero
block parameter space. The reverse map remains to be constructed. -/
noncomputable def planeKernelToTraceParameters {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    LinearMap.ker (planeObservation ell) →ₗ[ℝ]
      LinearMap.ker (planeKernelParameterTrace ell) :=
  (planeKernelBlockParameters ell).codRestrict
    (LinearMap.ker (planeKernelParameterTrace ell))
    (fun Q => LinearMap.mem_ker.mpr
      (plane_kernel_block_parameters_trace_zero ell Q))

theorem plane_kernel_to_trace_parameters_injective {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) :
    Function.Injective (planeKernelToTraceParameters ell) := by
  intro A B h
  apply plane_kernel_block_parameters_injective ell
  exact congrArg Subtype.val h

/-- One prescribed endomorphism for each orthogonal spatial block. -/
noncomputable def planeParameterBlockOperator {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
    Module.End ℝ (planeBlockSpace ell b) := by
  cases b with
  | inl q => exact p.1 q • LinearMap.id
  | inr _ =>
      exact ((planeSymmetricEndomorphismMatrixEquiv
        ((planeSampledEuclideanSpan ell)ᗮ)).symm p.2).val

/-- The orthogonal block decomposition as an explicit linear equivalence. -/
noncomputable def planeBlockInternalEquiv {ι : Type*}
    (ell : ι → Vector3) :
    DirectSum (Sum (Quotient (planeComponentSetoid ell)) Unit)
      (fun b => planeBlockSpace ell b) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3) := by
  classical
  exact LinearEquiv.ofBijective (DirectSum.coeLinearMap (planeBlockSpace ell))
    (plane_block_spaces_isInternal ell)

/-- Assemble a spatial operator from component scalar actions and the
complement matrix by conjugating the direct-sum block operator. -/
noncomputable def planeParameterEuclideanOperator {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    Module.End ℝ (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact (planeBlockInternalEquiv ell).conj
    (DirectSum.lmap (planeParameterBlockOperator ell p))

/-- The assembled operator has precisely the prescribed action on every
orthogonal spatial block. -/
theorem plane_parameter_euclidean_operator_block_apply {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit)
    (v : planeBlockSpace ell b) :
    planeParameterEuclideanOperator ell p v.val =
      (planeParameterBlockOperator ell p b v).val := by
  classical
  let e := planeBlockInternalEquiv ell
  have he : e.symm v.val =
      DirectSum.of (fun b => planeBlockSpace ell b) b v := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact DirectSum.coeLinearMap_of (planeBlockSpace ell) b v |>.symm
  calc
    planeParameterEuclideanOperator ell p v.val =
        e (DirectSum.lmap (planeParameterBlockOperator ell p)
          (e.symm v.val)) := by
      rfl
    _ = e (DirectSum.of (fun b => planeBlockSpace ell b) b
          (planeParameterBlockOperator ell p b v)) := by
      rw [he, DirectSum.lmap_of]
    _ = (planeParameterBlockOperator ell p b v).val := by
      exact DirectSum.coeLinearMap_of (planeBlockSpace ell) b
        (planeParameterBlockOperator ell p b v)

/-- Every prescribed block action is self-adjoint. -/
theorem plane_parameter_block_operator_symmetric {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
    (planeParameterBlockOperator ell p b).IsSymmetric := by
  cases b with
  | inl q =>
      change ((p.1 q) • (LinearMap.id : Module.End ℝ _)).IsSymmetric
      exact LinearMap.IsSymmetric.id.smul (by simp)
  | inr u =>
      change ((planeSymmetricEndomorphismMatrixEquiv
        ((planeSampledEuclideanSpan ell)ᗮ)).symm p.2).val.IsSymmetric
      exact ((planeSymmetricEndomorphismMatrixEquiv
        ((planeSampledEuclideanSpan ell)ᗮ)).symm p.2).property

/-- Orthogonality of the blocks upgrades self-adjointness on each block to
self-adjointness of the assembled operator on three-space. -/
theorem plane_parameter_euclidean_operator_symmetric {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    (planeParameterEuclideanOperator ell p).IsSymmetric := by
  let T := planeParameterEuclideanOperator ell p
  have hpair (b c : Sum (Quotient (planeComponentSetoid ell)) Unit)
      (x y : EuclideanSpace ℝ (Fin 3))
      (hx : x ∈ planeBlockSpace ell b) (hy : y ∈ planeBlockSpace ell c) :
      ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    by_cases hbc : b = c
    · subst c
      have hsym := (plane_parameter_block_operator_symmetric ell p b)
        ⟨x, hx⟩ ⟨y, hy⟩
      have hxEq : T x = (planeParameterBlockOperator ell p b ⟨x, hx⟩).val :=
        plane_parameter_euclidean_operator_block_apply ell p b ⟨x, hx⟩
      have hyEq : T y = (planeParameterBlockOperator ell p b ⟨y, hy⟩).val :=
        plane_parameter_euclidean_operator_block_apply ell p b ⟨y, hy⟩
      rw [hxEq, hyEq]
      exact hsym
    · have hxT : T x ∈ planeBlockSpace ell b := by
        rw [show T x = (planeParameterBlockOperator ell p b ⟨x, hx⟩).val from
          plane_parameter_euclidean_operator_block_apply ell p b ⟨x, hx⟩]
        exact (planeParameterBlockOperator ell p b ⟨x, hx⟩).property
      have hyT : T y ∈ planeBlockSpace ell c := by
        rw [show T y = (planeParameterBlockOperator ell p c ⟨y, hy⟩).val from
          plane_parameter_euclidean_operator_block_apply ell p c ⟨y, hy⟩]
        exact (planeParameterBlockOperator ell p c ⟨y, hy⟩).property
      have hleft := (plane_block_spaces_orthogonal ell).pairwise hbc hxT y hy
      have hright := (plane_block_spaces_orthogonal ell).pairwise hbc hx (T y) hyT
      have hleft' : ⟪T x, y⟫_ℝ = 0 := by
        simpa only [real_inner_comm] using hleft
      have hright' : ⟪x, T y⟫_ℝ = 0 := by
        simpa only [real_inner_comm] using hright
      exact hleft'.trans hright'.symm
  intro x y
  have hx : x ∈ ⨆ b, planeBlockSpace ell b := by
    rw [plane_block_spaces_iSup_eq_top]
    trivial
  have hmain : ∀ z, ⟪T x, z⟫_ℝ = ⟪x, T z⟫_ℝ := by
    refine Submodule.iSup_induction (planeBlockSpace ell)
      (motive := fun u => ∀ z, ⟪T u, z⟫_ℝ = ⟪u, T z⟫_ℝ)
      hx ?_ ?_ ?_
    · intro b u hu z
      have hz : z ∈ ⨆ c, planeBlockSpace ell c := by
        rw [plane_block_spaces_iSup_eq_top]
        trivial
      refine Submodule.iSup_induction (planeBlockSpace ell)
        (motive := fun w => ⟪T u, w⟫_ℝ = ⟪u, T w⟫_ℝ)
        hz ?_ ?_ ?_
      · intro c w hw
        exact hpair b c u w hu hw
      · simp
      · intro w z hpw hpz
        simp only [map_add, inner_add_right, hpw, hpz]
    · intro z
      simp
    · intro u v hpu hpv z
      simp only [map_add, inner_add_left, hpu z, hpv z]
  exact hmain y

/-- The assembled operator preserves each specified block. -/
theorem plane_parameter_euclidean_operator_block_invariant {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
    Set.MapsTo (planeParameterEuclideanOperator ell p)
      (planeBlockSpace ell b) (planeBlockSpace ell b) := by
  intro v hv
  rw [show planeParameterEuclideanOperator ell p v =
    (planeParameterBlockOperator ell p b ⟨v, hv⟩).val from
      plane_parameter_euclidean_operator_block_apply ell p b ⟨v, hv⟩]
  exact (planeParameterBlockOperator ell p b ⟨v, hv⟩).property

/-- Restricting the assembled operator to a block recovers the prescribed
endomorphism on that block. -/
theorem plane_parameter_euclidean_operator_restrict {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (b : Sum (Quotient (planeComponentSetoid ell)) Unit) :
    (planeParameterEuclideanOperator ell p).restrict
      (plane_parameter_euclidean_operator_block_invariant ell p b) =
        planeParameterBlockOperator ell p b := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact plane_parameter_euclidean_operator_block_apply ell p b v

theorem plane_parameter_component_block_trace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (q : Quotient (planeComponentSetoid ell)) :
    (planeParameterBlockOperator ell p (.inl q)).trace ℝ _ =
      (Module.finrank ℝ (planeComponentEuclideanSpace ell q) : ℝ) * p.1 q := by
  change (LinearMap.trace ℝ (planeBlockSpace ell (.inl q)))
    ((p.1 q) • (LinearMap.id : Module.End ℝ (planeBlockSpace ell (.inl q)))) = _
  rw [map_smul, LinearMap.trace_id]
  simp only [smul_eq_mul, planeBlockSpace]
  exact mul_comm _ _

theorem plane_parameter_complement_block_trace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    (planeParameterBlockOperator ell p (.inr ())).trace ℝ _ =
      p.2.val.trace := by
  change ((planeSymmetricEndomorphismMatrixEquiv
    ((planeSampledEuclideanSpan ell)ᗮ)).symm p.2).val.trace ℝ _ = _
  rw [plane_symmetric_endomorphism_matrix_trace]
  simp

/-- The trace of the assembled spatial operator is exactly the weighted
component-plus-complement trace functional. -/
theorem plane_parameter_euclidean_operator_trace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    (planeParameterEuclideanOperator ell p).trace ℝ _ =
      planeKernelParameterTrace ell p := by
  classical
  rw [LinearMap.trace_eq_sum_trace_restrict
    (plane_block_spaces_isInternal ell)
    (plane_parameter_euclidean_operator_block_invariant ell p)]
  simp_rw [plane_parameter_euclidean_operator_restrict]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  simp_rw [plane_parameter_component_block_trace]
  rw [plane_parameter_complement_block_trace]
  rfl

/-- The assembled Euclidean operator, returned to the paper's coordinate
matrix representation. -/
noncomputable def planeParameterTensor {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) : Tensor3 :=
  planeTensorEuclideanEquiv.symm (planeParameterEuclideanOperator ell p)

theorem plane_parameter_tensor_action {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    planeTensorEuclideanAction (planeParameterTensor ell p) =
      planeParameterEuclideanOperator ell p := by
  rw [← plane_tensor_euclidean_equiv_apply]
  exact planeTensorEuclideanEquiv.apply_symm_apply _

theorem plane_parameter_tensor_symmetric {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    (planeParameterTensor ell p).transpose = planeParameterTensor ell p := by
  apply (plane_tensor_euclidean_action_symmetric_iff _).mp
  rw [plane_parameter_tensor_action]
  exact plane_parameter_euclidean_operator_symmetric ell p

theorem plane_parameter_tensor_trace {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ))) :
    (planeParameterTensor ell p).trace = planeKernelParameterTrace ell p := by
  rw [← plane_tensor_euclidean_action_trace,
    plane_parameter_tensor_action,
    plane_parameter_euclidean_operator_trace]

/-- Every trace-zero parameter tuple assembles to a symmetric trace-free
coordinate tensor. -/
theorem plane_parameter_tensor_stf {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : LinearMap.ker (planeKernelParameterTrace ell)) :
    IsSTF (planeParameterTensor ell p.val) := by
  constructor
  · exact plane_parameter_tensor_symmetric ell p.val
  · rw [plane_parameter_tensor_trace]
    exact p.property

theorem plane_normal_euclidean_component_mem {ι : Type*}
    (ell : ι → Vector3) (i : ι) :
    planeVectorEuclideanEquiv (ell i) ∈
      planeComponentEuclideanSpace ell
        (Quotient.mk (planeComponentSetoid ell) i) := by
  change planeVectorEuclideanEquiv (ell i) ∈
    (planeComponentSpan ell i).map planeVectorEuclideanEquiv.toLinearMap
  exact ⟨ell i, plane_component_self_mem ell i, rfl⟩

/-- The tensor assembled from block parameters has the prescribed scalar
action on every sampled normal. -/
theorem plane_parameter_tensor_normal_action {ι : Type*} [Fintype ι]
    (ell : ι → Vector3)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (i : ι) :
    planeParameterTensor ell p *ᵥ ell i =
      p.1 (Quotient.mk (planeComponentSetoid ell) i) • ell i := by
  let q := Quotient.mk (planeComponentSetoid ell) i
  have hmem : planeVectorEuclideanEquiv (ell i) ∈
      planeBlockSpace ell (.inl q) :=
    plane_normal_euclidean_component_mem ell i
  have h := plane_parameter_euclidean_operator_block_apply ell p (.inl q)
    ⟨planeVectorEuclideanEquiv (ell i), hmem⟩
  change planeParameterEuclideanOperator ell p
    (planeVectorEuclideanEquiv (ell i)) =
      p.1 q • planeVectorEuclideanEquiv (ell i) at h
  apply planeVectorEuclideanEquiv.injective
  rw [map_smul]
  have hQ : planeTensorEuclideanAction (planeParameterTensor ell p)
      (planeVectorEuclideanEquiv (ell i)) =
        p.1 q • planeVectorEuclideanEquiv (ell i) := by
    rw [plane_parameter_tensor_action]
    exact h
  simpa [plane_tensor_euclidean_action_apply] using hQ

/-- Unit sampled normals have zero plane-turn reading for every assembled
block-parameter tensor. -/
theorem plane_parameter_tensor_readout_zero {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (p : (Quotient (planeComponentSetoid ell) → ℝ) ×
      symmetricMatrixSubspace
        (Fin (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ)))
    (i : ι) :
    planeReadout (planeParameterTensor ell p) (ell i) = 0 := by
  let a := p.1 (Quotient.mk (planeComponentSetoid ell) i)
  have haction : planeParameterTensor ell p *ᵥ ell i = a • ell i :=
    plane_parameter_tensor_normal_action ell p i
  have hapsidal : apsidalReadout (planeParameterTensor ell p) (ell i) = a := by
    rw [apsidalReadout, haction, dotProduct_smul, hunit]
    simp
  apply (plane_readout_zero_iff _ _).mpr
  rwa [hapsidal]

/-- A trace-zero block tuple assembles to an actual invisible STF tensor. -/
noncomputable def planeTraceParameterToKernel {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (p : LinearMap.ker (planeKernelParameterTrace ell)) :
    LinearMap.ker (planeObservation ell) := by
  refine ⟨⟨planeParameterTensor ell p.val,
    plane_parameter_tensor_stf ell p⟩, ?_⟩
  funext i
  exact plane_parameter_tensor_readout_zero ell hunit p.val i

theorem plane_trace_parameter_roundtrip_scalars {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (p : LinearMap.ker (planeKernelParameterTrace ell)) :
    planeKernelComponentScalars ell (planeTraceParameterToKernel ell hunit p) =
      p.val.1 := by
  funext q
  have hq : Quotient.mk (planeComponentSetoid ell) q.out = q :=
    Quotient.out_eq q
  have haction := plane_parameter_tensor_normal_action ell p.val q.out
  rw [hq] at haction
  change apsidalReadout (planeParameterTensor ell p.val) (ell q.out) = p.val.1 q
  rw [apsidalReadout, haction, dotProduct_smul, hunit]
  simp

theorem plane_trace_parameter_roundtrip_complement {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (p : LinearMap.ker (planeKernelParameterTrace ell)) :
    planeKernelComplementMatrix ell (planeTraceParameterToKernel ell hunit p) =
      p.val.2 := by
  let e := planeSymmetricEndomorphismMatrixEquiv
    ((planeSampledEuclideanSpan ell)ᗮ)
  have hcomp : planeKernelComplementAction ell
      (planeTraceParameterToKernel ell hunit p) = e.symm p.val.2 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hblock := plane_parameter_euclidean_operator_block_apply
      ell p.val (.inr ()) v
    change planeParameterEuclideanOperator ell p.val v.val =
      (e.symm p.val.2).val v at hblock
    change planeTensorEuclideanAction (planeParameterTensor ell p.val) v.val =
      (e.symm p.val.2).val v
    rw [plane_parameter_tensor_action]
    exact hblock
  change e (planeKernelComplementAction ell
    (planeTraceParameterToKernel ell hunit p)) = p.val.2
  rw [hcomp, e.apply_symm_apply]

/-- Extracting parameters from the assembled invisible tensor returns the
original trace-zero tuple. -/
theorem plane_trace_parameter_roundtrip {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1)
    (p : LinearMap.ker (planeKernelParameterTrace ell)) :
    planeKernelToTraceParameters ell
      (planeTraceParameterToKernel ell hunit p) = p := by
  apply Subtype.ext
  change planeKernelBlockParameters ell
    (planeTraceParameterToKernel ell hunit p) = p.val
  apply Prod.ext
  · exact plane_trace_parameter_roundtrip_scalars ell hunit p
  · exact plane_trace_parameter_roundtrip_complement ell hunit p

theorem plane_kernel_to_trace_parameters_surjective {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    Function.Surjective (planeKernelToTraceParameters ell) := by
  intro p
  exact ⟨planeTraceParameterToKernel ell hunit p,
    plane_trace_parameter_roundtrip ell hunit p⟩

/-- Exact linear equivalence between the actual plane-observation kernel
and the trace-zero block parameter space. -/
noncomputable def planeKernelTraceEquiv {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) :
    LinearMap.ker (planeObservation ell) ≃ₗ[ℝ]
      LinearMap.ker (planeKernelParameterTrace ell) :=
  LinearEquiv.ofBijective (planeKernelToTraceParameters ell)
    ⟨plane_kernel_to_trace_parameters_injective ell,
      plane_kernel_to_trace_parameters_surjective ell hunit⟩

/-- The abstract trace-constrained block parameters have the number of
degrees of freedom printed in Theorem 3.1. Identifying these parameters
with the actual plane-observation kernel remains a separate theorem. -/
theorem plane_kernel_parameter_trace_finrank {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) (i : ι) :
    Module.finrank ℝ (LinearMap.ker (planeKernelParameterTrace ell)) =
      planeComponentCount ell +
        (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ) *
          (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ + 1) / 2 - 1 := by
  classical
  let q : Quotient (planeComponentSetoid ell) :=
    Quotient.mk (planeComponentSetoid ell) i
  have hwidth : (Module.finrank ℝ (planeComponentEuclideanSpace ell q) : ℝ) ≠ 0 := by
    exact_mod_cast (plane_component_euclidean_finrank_pos ell hunit q).ne'
  have htrace : planeKernelParameterTrace ell =
      planeBlockParameterTrace
        (fun p => (Module.finrank ℝ (planeComponentEuclideanSpace ell p) : ℝ))
        (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ) := by
    rfl
  rw [htrace]
  simpa [planeComponentCount] using
    plane_block_parameter_trace_kernel_finrank
      (fun p => (Module.finrank ℝ (planeComponentEuclideanSpace ell p) : ℝ))
      (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ) q hwidth

/-- The manuscript's printed expression is a rigorous upper bound for the
actual plane-observation kernel. Equality still requires surjectivity of the
block-parameter map. -/
theorem plane_kernel_finrank_le_printed_formula {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) (i : ι) :
    Module.finrank ℝ (LinearMap.ker (planeObservation ell)) ≤
      planeComponentCount ell +
        (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ) *
          (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ + 1) / 2 - 1 := by
  rw [← plane_kernel_parameter_trace_finrank ell hunit i]
  exact LinearMap.finrank_le_finrank_of_injective
    (plane_kernel_to_trace_parameters_injective ell)

/-- PUB06 Theorem 3.1: the actual plane-turn null space has the exact
dimension printed in the manuscript for a finite nonempty unit-normal
family. -/
theorem plane_kernel_finrank_eq_printed_formula {ι : Type*} [Fintype ι]
    (ell : ι → Vector3) (hunit : ∀ i, ell i ⬝ᵥ ell i = 1) (i : ι) :
    Module.finrank ℝ (LinearMap.ker (planeObservation ell)) =
      planeComponentCount ell +
        (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ) *
          (Module.finrank ℝ (planeSampledEuclideanSpan ell)ᗮ + 1) / 2 - 1 := by
  calc
    Module.finrank ℝ (LinearMap.ker (planeObservation ell)) =
        Module.finrank ℝ (LinearMap.ker (planeKernelParameterTrace ell)) :=
      (planeKernelTraceEquiv ell hunit).finrank_eq
    _ = _ := plane_kernel_parameter_trace_finrank ell hunit i

end Continuance.OrbitalQuadrupole
