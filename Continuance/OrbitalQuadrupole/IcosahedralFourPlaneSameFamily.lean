import Continuance.OrbitalQuadrupole.IcosahedralFourPlaneCoordinates

/-!
# PUB06 Corollary 5.2: same-family two-plane erasures

Cyclic permutations of the three spatial coordinates transport the
first exact four-retained sum-of-squares proof to the other two pairs
whose printed normals occupy the same coordinate plane.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

/-- Coordinates of the same STF tensor after the cyclic relabeling that
sends the source `yz` normal pair to the `xy` normal pair. -/
def icoCycleCoordinates (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-q 0-q 1, q 0, q 3, q 4, q 2]

/-- Reverse cyclic relabeling sends the `yz` normal pair to the `xz` pair. -/
def icoReverseCycleCoordinates (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![q 1, -q 0-q 1, q 4, q 2, q 3]

def icoCycleIndex : Fin 6 → Fin 6 := ![2,3,4,5,0,1]
def icoFlipZIndex : Fin 6 → Fin 6 := ![1,0,2,3,5,4]
def icoFlipZCoordinates (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![q 0,q 1,q 2,-q 3,-q 4]

theorem ico_cycle_plane_energy (i : Fin 6) (q : Fin 5 → ℝ) :
    icoPlaneCoordinateEnergy (icoCycleIndex i) q =
      icoPlaneCoordinateEnergy i (icoCycleCoordinates q) := by
  fin_cases i <;>
    simp [icoCycleIndex, icoPlaneCoordinateEnergy,
      icoCycleCoordinates] <;>
    ring

theorem ico_flip_z_plane_energy (i : Fin 6) (q : Fin 5 → ℝ) :
    icoPlaneCoordinateEnergy (icoFlipZIndex i) q =
      icoPlaneCoordinateEnergy i (icoFlipZCoordinates q) := by
  fin_cases i <;>
    simp [icoFlipZIndex, icoPlaneCoordinateEnergy,
      icoFlipZCoordinates] <;>
    ring

theorem ico_flip_z_frobenius (q : Fin 5 → ℝ) :
    (stfMatrix (icoFlipZCoordinates q) *
      stfMatrix (icoFlipZCoordinates q)).trace =
      (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates,
    stf_frobenius_sq_coordinates]
  simp [icoFlipZCoordinates]

theorem ico_cycle_frobenius (q : Fin 5 → ℝ) :
    (stfMatrix (icoCycleCoordinates q) *
      stfMatrix (icoCycleCoordinates q)).trace =
      (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates,
    stf_frobenius_sq_coordinates]
  simp [icoCycleCoordinates]
  ring

theorem ico_reverse_cycle_frobenius (q : Fin 5 → ℝ) :
    (stfMatrix (icoReverseCycleCoordinates q) *
      stfMatrix (icoReverseCycleCoordinates q)).trace =
      (stfMatrix q * stfMatrix q).trace := by
  rw [stf_frobenius_sq_coordinates,
    stf_frobenius_sq_coordinates]
  simp [icoReverseCycleCoordinates]
  ring

theorem ico_cycle_pair_energy (q : Fin 5 → ℝ) :
    icoPlaneCoordinateEnergy 0 (icoCycleCoordinates q) +
      icoPlaneCoordinateEnergy 1 (icoCycleCoordinates q) =
    icoPlaneCoordinateEnergy 2 q + icoPlaneCoordinateEnergy 3 q := by
  simp [icoPlaneCoordinateEnergy, icoCycleCoordinates]
  ring

theorem ico_reverse_cycle_pair_energy (q : Fin 5 → ℝ) :
    icoPlaneCoordinateEnergy 0 (icoReverseCycleCoordinates q) +
      icoPlaneCoordinateEnergy 1 (icoReverseCycleCoordinates q) =
    icoPlaneCoordinateEnergy 4 q + icoPlaneCoordinateEnergy 5 q := by
  simp [icoPlaneCoordinateEnergy, icoReverseCycleCoordinates]
  ring

theorem ico_cycle_defect_transfer (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect 2 3 *ᵥ q) =
      icoCycleCoordinates q ⬝ᵥ
        (icoFourRetainedDefect 0 1 *ᵥ icoCycleCoordinates q) := by
  rw [ico_four_retained_defect_source,
    ico_four_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout 2 q,
    ← ico_plane_coordinate_energy_eq_readout 3 q,
    ← ico_plane_coordinate_energy_eq_readout 0 (icoCycleCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout 1 (icoCycleCoordinates q),
    ico_cycle_frobenius]
  have h := ico_cycle_pair_energy q
  linarith

theorem ico_reverse_cycle_defect_transfer (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoFourRetainedDefect 4 5 *ᵥ q) =
      icoReverseCycleCoordinates q ⬝ᵥ
        (icoFourRetainedDefect 0 1 *ᵥ icoReverseCycleCoordinates q) := by
  rw [ico_four_retained_defect_source,
    ico_four_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout 4 q,
    ← ico_plane_coordinate_energy_eq_readout 5 q,
    ← ico_plane_coordinate_energy_eq_readout 0 (icoReverseCycleCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout 1 (icoReverseCycleCoordinates q),
    ico_reverse_cycle_frobenius]
  have h := ico_reverse_cycle_pair_energy q
  linarith

theorem ico_same_family_pair_defect_nonneg (q : Fin 5 → ℝ) :
    0 ≤ q ⬝ᵥ (icoFourRetainedDefect 2 3 *ᵥ q) ∧
    0 ≤ q ⬝ᵥ (icoFourRetainedDefect 4 5 *ᵥ q) := by
  constructor
  · rw [ico_cycle_defect_transfer]
    exact ico_first_erased_pair_defect_nonneg _
  · rw [ico_reverse_cycle_defect_transfer]
    exact ico_first_erased_pair_defect_nonneg _

theorem ico_second_erased_pair_zero_witness :
    let q : Fin 5 → ℝ := ![1,-1,0,0,0]
    q ⬝ᵥ (icoFourRetainedDefect 2 3 *ᵥ q) = 0 ∧
    0 < (stfMatrix q * stfMatrix q).trace := by
  dsimp
  constructor
  · rw [ico_cycle_defect_transfer,
      ico_first_erased_pair_defect_sos]
    norm_num [icoCycleCoordinates]
  · rw [stf_frobenius_sq_coordinates]
    norm_num

theorem ico_third_erased_pair_zero_witness :
    let q : Fin 5 → ℝ := ![1,0,0,0,0]
    q ⬝ᵥ (icoFourRetainedDefect 4 5 *ᵥ q) = 0 ∧
    0 < (stfMatrix q * stfMatrix q).trace := by
  dsimp
  constructor
  · rw [ico_reverse_cycle_defect_transfer,
      ico_first_erased_pair_defect_sos]
    norm_num [icoReverseCycleCoordinates]
  · rw [stf_frobenius_sq_coordinates]
    norm_num

/-- The other two same-coordinate-family pairs also have sharp 2/5
four-retained least sensitivity. -/
theorem ico_same_family_four_retained_min_sensitivity :
    ((∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({2,3} : Finset (Fin 6))) Q) ∧
     (∃ Q : stfSubspace,
       0 < (Q.val * Q.val).trace ∧
       icoRetainedEnergy (Finset.univ \ ({2,3} : Finset (Fin 6))) Q =
         (2/5:ℝ) * (Q.val * Q.val).trace)) ∧
    ((∀ Q : stfSubspace,
      (2/5:ℝ) * (Q.val * Q.val).trace ≤
        icoRetainedEnergy (Finset.univ \ ({4,5} : Finset (Fin 6))) Q) ∧
     (∃ Q : stfSubspace,
       0 < (Q.val * Q.val).trace ∧
       icoRetainedEnergy (Finset.univ \ ({4,5} : Finset (Fin 6))) Q =
         (2/5:ℝ) * (Q.val * Q.val).trace)) := by
  constructor
  · exact ico_four_retained_min_of_defect_certificate
      2 3 (by decide)
      (fun q => (ico_same_family_pair_defect_nonneg q).1)
      ![1,-1,0,0,0]
      ico_second_erased_pair_zero_witness.1
      ico_second_erased_pair_zero_witness.2
  · exact ico_four_retained_min_of_defect_certificate
      4 5 (by decide)
      (fun q => (ico_same_family_pair_defect_nonneg q).2)
      ![1,0,0,0,0]
      ico_third_erased_pair_zero_witness.1
      ico_third_erased_pair_zero_witness.2

end Continuance.OrbitalQuadrupole
