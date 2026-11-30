import Continuance.OrbitalQuadrupole.PlaneKernel

/-!
# PUB06 Theorem 4.1: two full orbital readings

The source observes the complete vectors `Q *ᵥ n`, reconstructed from its
separated plane-turn and apsidal channels. This file uses that exact vector
observation, with symmetric trace-free `Q` as its domain.
-/

namespace Continuance.OrbitalQuadrupole

open Matrix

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

end Continuance.OrbitalQuadrupole
