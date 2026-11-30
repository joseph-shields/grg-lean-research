import Continuance.OrbitalQuadrupole.TwoFullFrame

/-!
# PUB06 Theorem 4.1: exact ambiguity from one complete vector

A unit-normal full-vector readout is onto three-space: choose any independent
second normal and a compatible second vector, then use the already checked
two-reading existence theorem. Rank-nullity gives its kernel dimension `5-3=2`.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Every proposed first full vector occurs for some STF tensor. -/
theorem one_full_readout_surjective_of_unit (n : Vector3)
    (hunit : n ⬝ᵥ n = 1) : Function.Surjective (fullVectorReadout n) := by
  have hnzero : n ≠ 0 := by
    intro h
    simp [h] at hunit
  obtain ⟨m, hli⟩ : ∃ m : Vector3, LinearIndependent ℝ ![n, m] :=
    exists_linearIndependent_pair_of_one_lt_finrank (by simp [Vector3]) hnzero
  intro v
  let v2 : Vector3 := (m ⬝ᵥ v) • n
  have hcompat : twoFullCompatibility n m (v, v2) = 0 := by
    simp [twoFullCompatibility, v2, dotProduct_smul, hunit]
  obtain ⟨Q, hQ⟩ := (two_full_compatible_iff_exists n m hunit hli (v, v2)).mp hcompat
  exact ⟨Q, congrArg Prod.fst hQ⟩

/-- The source proof's exact two-dimensional one-reading ambiguity. -/
theorem one_full_readout_kernel_finrank_two_of_unit (n : Vector3)
    (hunit : n ⬝ᵥ n = 1) :
    Module.finrank ℝ (LinearMap.ker (fullVectorReadout n)) = 2 := by
  have hrange : Module.finrank ℝ (LinearMap.range (fullVectorReadout n)) = 3 := by
    rw [LinearMap.range_eq_top.mpr (one_full_readout_surjective_of_unit n hunit)]
    simp [Vector3]
  have hsum := (fullVectorReadout n).finrank_range_add_finrank_ker
  rw [stf_finrank_five, hrange] at hsum
  omega

end Continuance.OrbitalQuadrupole
