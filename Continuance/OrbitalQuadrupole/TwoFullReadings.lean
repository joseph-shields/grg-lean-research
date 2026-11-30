import Continuance.OrbitalQuadrupole.PlaneKernel
import Mathlib.LinearAlgebra.PID

/-!
# PUB06 Theorem 4.1: two full orbital readings

The source observes the complete vectors `Q *ᵥ n`, reconstructed from its
separated plane-turn and apsidal channels. This file uses that exact vector
observation, with symmetric trace-free `Q` as its domain.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix
open scoped InnerProductSpace

/-- One complete vector reading of an STF tensor at a sampled normal. -/
def fullVectorReadout (n : Vector3) : stfSubspace →ₗ[ℝ] Vector3 where
  toFun Q := Q.val *ᵥ n
  map_add' := by
    intro Q R
    simp [Matrix.add_mulVec]
  map_smul' := by
    intro c Q
    simp [Matrix.smul_mulVec]

/-- The two complete vectors in the source theorem. -/
def twoFullReadout (n m : Vector3) : stfSubspace →ₗ[ℝ] Vector3 × Vector3 :=
  (fullVectorReadout n).prod (fullVectorReadout m)

/-- The scalar compatibility equation imposed by matrix symmetry on two
proposed complete vector readings. -/
def twoFullCompatibility (n m : Vector3) : Vector3 × Vector3 →ₗ[ℝ] ℝ where
  toFun v := n ⬝ᵥ v.2 - m ⬝ᵥ v.1
  map_add' := by
    intro v w
    simp [dotProduct_add]
    ring
  map_smul' := by
    intro c v
    simp [dotProduct_smul]
    ring

/-- Every actual pair of full readings obeys the source's exact symmetry
consistency equation. -/
theorem two_full_readout_consistent (n m : Vector3) (Q : stfSubspace) :
    twoFullCompatibility n m (twoFullReadout n m Q) = 0 := by
  have hcomm : n ⬝ᵥ (Q.val *ᵥ m) = m ⬝ᵥ (Q.val *ᵥ n) :=
    (show Q.val.IsSymm from Q.property.1).dotProduct_mulVec_comm
  exact sub_eq_zero.mpr hcomm

/-- One complete vector reading leaves at least two independent STF tensor
degrees of freedom, regardless of the chosen normal. -/
theorem one_full_readout_kernel_finrank_ge_two (n : Vector3) :
    2 ≤ Module.finrank ℝ (LinearMap.ker (fullVectorReadout n)) := by
  have hrange : Module.finrank ℝ (LinearMap.range (fullVectorReadout n)) ≤ 3 := by
    calc
      Module.finrank ℝ (LinearMap.range (fullVectorReadout n)) ≤
          Module.finrank ℝ Vector3 := Submodule.finrank_le _
      _ = 3 := by simp [Vector3]
  have hsum := (fullVectorReadout n).finrank_range_add_finrank_ker
  rw [stf_finrank_five] at hsum
  omega

theorem one_full_readout_not_injective (n : Vector3) :
    ¬ Function.Injective (fullVectorReadout n) := by
  intro hinj
  have hker : LinearMap.ker (fullVectorReadout n) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have hbound := one_full_readout_kernel_finrank_ge_two n
  rw [hker] at hbound
  norm_num at hbound

/-- For a unit first normal, the symmetry-consistency equation is a
nontrivial condition on proposed two-vector data. -/
theorem two_full_compatibility_nonzero (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) : twoFullCompatibility n m ≠ 0 := by
  intro hzero
  have h := congrArg
    (fun f : Vector3 × Vector3 →ₗ[ℝ] ℝ => f (0, n)) hzero
  simp [twoFullCompatibility, hunit] at h

/-- The compatible-pair data space has five real dimensions, matching the
STF tensor space. -/
theorem two_full_compatible_data_finrank_five (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) :
    Module.finrank ℝ (LinearMap.ker (twoFullCompatibility n m)) = 5 := by
  have hnonzero := two_full_compatibility_nonzero n m hunit
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hnonzero
  have hdomain : Module.finrank ℝ (Vector3 × Vector3) = 6 := by
    simp [Vector3]
  rw [hdomain] at hdim
  omega

/-- A trace-zero endomorphism on a vector space of dimension at most one
vanishes. This is the last-step trace argument in the two-normal proof. -/
private theorem end_eq_zero_of_finrank_le_one_of_trace_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hfin : Module.finrank ℝ E ≤ 1) (f : E →ₗ[ℝ] E)
    (htrace : f.trace ℝ E = 0) : f = 0 := by
  by_cases hzero : Module.finrank ℝ E = 0
  · ext x
    have hx : x = 0 := finrank_zero_iff_forall_zero.mp hzero x
    simp [hx]
  · have hone : Module.finrank ℝ E = 1 := by omega
    obtain ⟨c, hc, _⟩ := f.existsUnique_eq_smul_id_of_finrank_eq_one hone
    rw [hc] at htrace ⊢
    simp [LinearMap.trace_id, hone] at htrace
    simp [htrace]

/-- In a three-dimensional real inner-product space, a symmetric traceless
operator with a two-dimensional kernel is zero. -/
private theorem symmetric_end_eq_zero_of_large_kernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (f : E →ₗ[ℝ] E) (hsym : f.IsSymmetric)
    (hker : 2 ≤ Module.finrank ℝ (LinearMap.ker f))
    (htrace : f.trace ℝ E = 0) : f = 0 := by
  have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    have h := f.finrank_range_add_finrank_ker
    rw [hdim] at h
    omega
  have hrestricted :
      (f.restrict (fun x hx => LinearMap.mem_range_self f x)).trace ℝ (LinearMap.range f) = 0 := by
    simpa only [f.trace_restrict_eq_of_forall_mem (LinearMap.range f)] using htrace
  have hrestricted_zero := end_eq_zero_of_finrank_le_one_of_trace_zero
    hrange_le (f.restrict (fun x hx => LinearMap.mem_range_self f x)) hrestricted
  have hsq (x : E) : f (f x) = 0 := by
    have h := congrArg (fun g : LinearMap.range f →ₗ[ℝ] LinearMap.range f =>
      g ⟨f x, LinearMap.mem_range_self f x⟩) hrestricted_zero
    exact congrArg Subtype.val h
  ext x
  have hnorm : ⟪f x, f x⟫_ℝ = 0 := by
    rw [hsym x (f x)]
    simp [hsq]
  exact inner_self_eq_zero.mp hnorm

/-- A linearly independent pair in the kernel supplies the required two
kernel dimensions. -/
private theorem symmetric_end_eq_zero_of_two_kernel_vectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (f : E →ₗ[ℝ] E) (hsym : f.IsSymmetric)
    (htrace : f.trace ℝ E = 0) (u v : E)
    (hli : LinearIndependent ℝ ![u, v])
    (hu : f u = 0) (hv : f v = 0) : f = 0 := by
  have hspan : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (![u, v] : Fin 2 → E))) = 2 := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    simpa [Set.finrank] using h.symm
  have hspan_le : Submodule.span ℝ (Set.range (![u, v] : Fin 2 → E)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    fin_cases i <;> simp [LinearMap.mem_ker, hu, hv]
  have hker : 2 ≤ Module.finrank ℝ (LinearMap.ker f) := by
    rw [← hspan]
    exact Submodule.finrank_mono hspan_le
  exact symmetric_end_eq_zero_of_large_kernel hdim f hsym hker htrace

theorem two_full_readout_eq_zero_of_linearIndependent (n m : Vector3)
    (hli : LinearIndependent ℝ ![n, m]) (Q : stfSubspace)
    (hzero : twoFullReadout n m Q = 0) : Q = 0 := by
  have hn : Q.val *ᵥ n = 0 := by
    have h := congrArg Prod.fst hzero
    simpa [twoFullReadout, fullVectorReadout] using h
  have hm : Q.val *ᵥ m = 0 := by
    have h := congrArg Prod.snd hzero
    simpa [twoFullReadout, fullVectorReadout] using h
  let e := planeVectorEuclideanEquiv
  let f := planeTensorEuclideanAction Q.val
  have hli' : LinearIndependent ℝ ![e n, e m] := by
    have heker : e.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
    have h := hli.map' e.toLinearMap heker
    convert h using 1
    ext i
    fin_cases i <;> rfl
  have hfn : f (e n) = 0 := by
    simp [f, plane_tensor_euclidean_action_apply, e, hn]
  have hfm : f (e m) = 0 := by
    simp [f, plane_tensor_euclidean_action_apply, e, hm]
  have hsym : f.IsSymmetric := plane_tensor_euclidean_action_symmetric Q.val Q.property.1
  have htrace : f.trace ℝ _ = 0 := by
    rw [plane_tensor_euclidean_action_trace]
    exact Q.property.2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hfeq := symmetric_end_eq_zero_of_two_kernel_vectors hdim f hsym htrace
    (e n) (e m) hli' hfn hfm
  have hQ : Q.val = 0 := by
    apply planeTensorEuclideanEquiv.injective
    simpa [plane_tensor_euclidean_equiv_apply, planeTensorEuclideanAction, f] using hfeq
  exact Subtype.ext hQ

/-- Two independent full-vector normals uniquely determine an STF tensor. -/
theorem two_full_readout_injective_of_linearIndependent (n m : Vector3)
    (hli : LinearIndependent ℝ ![n, m]) :
    Function.Injective (twoFullReadout n m) := by
  intro Q R h
  have hsub : twoFullReadout n m (Q - R) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp
    (two_full_readout_eq_zero_of_linearIndependent n m hli (Q - R) hsub)

/-- Restrict the actual two-vector map to data satisfying the source
compatibility equation. -/
def twoFullCompatibleReadout (n m : Vector3) :
    stfSubspace →ₗ[ℝ] LinearMap.ker (twoFullCompatibility n m) :=
  (twoFullReadout n m).codRestrict (LinearMap.ker (twoFullCompatibility n m))
    (fun Q => LinearMap.mem_ker.mpr (two_full_readout_consistent n m Q))

/-- For two independent normals, the actual STF tensor space is linearly
equivalent to the exact compatible-pair space. -/
noncomputable def twoFullCompatibleEquiv (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) (hli : LinearIndependent ℝ ![n, m]) :
    stfSubspace ≃ₗ[ℝ] LinearMap.ker (twoFullCompatibility n m) :=
  (twoFullCompatibleReadout n m).linearEquivOfInjective
    (by
      intro Q R h
      exact two_full_readout_injective_of_linearIndependent n m hli
        (congrArg Subtype.val h))
    (by rw [stf_finrank_five, two_full_compatible_data_finrank_five n m hunit])

/-- The manuscript's one scalar consistency condition is also sufficient
for exact data from two independent unit normals. -/
theorem two_full_compatible_iff_exists (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) (hli : LinearIndependent ℝ ![n, m])
    (v : Vector3 × Vector3) :
    twoFullCompatibility n m v = 0 ↔
      ∃ Q : stfSubspace, twoFullReadout n m Q = v := by
  constructor
  · intro hv
    let w : LinearMap.ker (twoFullCompatibility n m) :=
      ⟨v, LinearMap.mem_ker.mpr hv⟩
    obtain ⟨Q, hQ⟩ := (twoFullCompatibleEquiv n m hunit hli).surjective w
    exact ⟨Q, congrArg Subtype.val hQ⟩
  · rintro ⟨Q, rfl⟩
    exact two_full_readout_consistent n m Q

/-- The independent-normal condition in the preceding theorems is exactly
the source's nonparallel condition when the first normal is unit. -/
theorem two_full_readout_injective_of_nonparallel (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) (hnotparallel : ∀ c : ℝ, c • n ≠ m) :
    Function.Injective (twoFullReadout n m) := by
  have hn : n ≠ 0 := by
    intro h
    simp [h] at hunit
  exact two_full_readout_injective_of_linearIndependent n m
    ((LinearIndependent.pair_iff' hn).mpr hnotparallel)

theorem two_full_compatible_iff_exists_of_nonparallel (n m : Vector3)
    (hunit : n ⬝ᵥ n = 1) (hnotparallel : ∀ c : ℝ, c • n ≠ m)
    (v : Vector3 × Vector3) :
    twoFullCompatibility n m v = 0 ↔
      ∃ Q : stfSubspace, twoFullReadout n m Q = v := by
  have hn : n ≠ 0 := by
    intro h
    simp [h] at hunit
  exact two_full_compatible_iff_exists n m hunit
    ((LinearIndependent.pair_iff' hn).mpr hnotparallel) v

end Continuance.OrbitalQuadrupole
