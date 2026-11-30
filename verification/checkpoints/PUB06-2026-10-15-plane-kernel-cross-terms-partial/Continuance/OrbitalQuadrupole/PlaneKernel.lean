import Continuance.OrbitalQuadrupole.Readout
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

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

end Continuance.OrbitalQuadrupole
