import Continuance.OrbitalQuadrupole.IcosahedralThreePlaneWorst

/-!
# PUB06 Corollary 5.2: three-plane symmetry transfer

The spatial-coordinate cycle and sign flip preserve the three-plane defect
and STF Frobenius norm, so a sharp representative certificate transfers to
other printed triples.
-/

namespace Continuance.OrbitalQuadrupole
open Matrix

theorem ico_cycle_three_defect (i j k : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoThreeRetainedDefect
      (icoCycleIndex i) (icoCycleIndex j) (icoCycleIndex k) *ᵥ q) =
    icoCycleCoordinates q ⬝ᵥ
      (icoThreeRetainedDefect i j k *ᵥ icoCycleCoordinates q) := by
  rw [ico_three_retained_defect_source,
    ico_three_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout (icoCycleIndex i) q,
    ← ico_plane_coordinate_energy_eq_readout (icoCycleIndex j) q,
    ← ico_plane_coordinate_energy_eq_readout (icoCycleIndex k) q,
    ← ico_plane_coordinate_energy_eq_readout i (icoCycleCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout j (icoCycleCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout k (icoCycleCoordinates q),
    ico_cycle_frobenius,
    ico_cycle_plane_energy i q,
    ico_cycle_plane_energy j q,
    ico_cycle_plane_energy k q]

theorem ico_flip_three_defect (i j k : Fin 6) (q : Fin 5 → ℝ) :
    q ⬝ᵥ (icoThreeRetainedDefect
      (icoFlipZIndex i) (icoFlipZIndex j) (icoFlipZIndex k) *ᵥ q) =
    icoFlipZCoordinates q ⬝ᵥ
      (icoThreeRetainedDefect i j k *ᵥ icoFlipZCoordinates q) := by
  rw [ico_three_retained_defect_source,
    ico_three_retained_defect_source]
  rw [← ico_plane_coordinate_energy_eq_readout (icoFlipZIndex i) q,
    ← ico_plane_coordinate_energy_eq_readout (icoFlipZIndex j) q,
    ← ico_plane_coordinate_energy_eq_readout (icoFlipZIndex k) q,
    ← ico_plane_coordinate_energy_eq_readout i (icoFlipZCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout j (icoFlipZCoordinates q),
    ← ico_plane_coordinate_energy_eq_readout k (icoFlipZCoordinates q),
    ico_flip_z_frobenius,
    ico_flip_z_plane_energy i q,
    ico_flip_z_plane_energy j q,
    ico_flip_z_plane_energy k q]

theorem ico_three_lower_cycle (i j k : Fin 6)
    (h : ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q)) :
    ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect
        (icoCycleIndex i) (icoCycleIndex j) (icoCycleIndex k) *ᵥ q) := by
  intro q
  rw [ico_cycle_three_defect]
  exact h _

theorem ico_three_lower_flip (i j k : Fin 6)
    (h : ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q)) :
    ∀ q : Fin 5 → ℝ,
      0 ≤ q ⬝ᵥ (icoThreeRetainedDefect
        (icoFlipZIndex i) (icoFlipZIndex j) (icoFlipZIndex k) *ᵥ q) := by
  intro q
  rw [ico_flip_three_defect]
  exact h _

def icoThreeSharpCertificate (i j k : Fin 6) : Prop :=
  (∀ q : Fin 5 → ℝ,
    0 ≤ q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q)) ∧
  (∃ q : Fin 5 → ℝ,
    q ⬝ᵥ (icoThreeRetainedDefect i j k *ᵥ q) = 0 ∧
    0 < (stfMatrix q * stfMatrix q).trace)

theorem ico_three_sharp_cycle (i j k : Fin 6)
    (h : icoThreeSharpCertificate i j k) :
    icoThreeSharpCertificate
      (icoCycleIndex i) (icoCycleIndex j) (icoCycleIndex k) := by
  rcases h with ⟨hn, ⟨w, hw, hp⟩⟩
  constructor
  · intro q
    rw [ico_cycle_three_defect]
    exact hn _
  · refine ⟨icoReverseCycleCoordinates w, ?_, ?_⟩
    · rw [ico_cycle_three_defect, ico_cycle_reverse_coordinates]
      exact hw
    · have ht := ico_cycle_frobenius (icoReverseCycleCoordinates w)
      rw [ico_cycle_reverse_coordinates] at ht
      rw [← ht]
      exact hp

theorem ico_three_sharp_flip (i j k : Fin 6)
    (h : icoThreeSharpCertificate i j k) :
    icoThreeSharpCertificate
      (icoFlipZIndex i) (icoFlipZIndex j) (icoFlipZIndex k) := by
  rcases h with ⟨hn, ⟨w, hw, hp⟩⟩
  constructor
  · intro q
    rw [ico_flip_three_defect]
    exact hn _
  · refine ⟨icoFlipZCoordinates w, ?_, ?_⟩
    · rw [ico_flip_three_defect, ico_flip_involutive_coordinates]
      exact hw
    · have ht := ico_flip_z_frobenius (icoFlipZCoordinates w)
      rw [ico_flip_involutive_coordinates] at ht
      rw [← ht]
      exact hp

/-- The sharp representative and its three symmetry partners are all
attained at the same exact three-retained sensitivity. -/
theorem ico_three_worst_orbit_certificates :
    icoThreeSharpCertificate 0 2 5 ∧
    icoThreeSharpCertificate 1 2 4 ∧
    icoThreeSharpCertificate 0 3 4 ∧
    icoThreeSharpCertificate 1 3 5 := by
  have h025 : icoThreeSharpCertificate 0 2 5 :=
    ⟨ico_three_worst_defect_nonneg,
      ⟨![0,0,-1,1,-1], ico_three_worst_zero_witness.1,
        by rw [ico_three_worst_zero_witness.2]; norm_num⟩⟩
  have h124 : icoThreeSharpCertificate 1 2 4 := by
    simpa [icoFlipZIndex] using ico_three_sharp_flip 0 2 5 h025
  have h241 : icoThreeSharpCertificate 2 4 1 := by
    simpa [icoCycleIndex] using ico_three_sharp_cycle 0 2 5 h025
  have h403 : icoThreeSharpCertificate 4 0 3 := by
    simpa [icoCycleIndex] using ico_three_sharp_cycle 2 4 1 h241
  have h513 : icoThreeSharpCertificate 5 1 3 := by
    simpa [icoFlipZIndex] using ico_three_sharp_flip 4 0 3 h403
  have h135 : icoThreeSharpCertificate 1 3 5 := by
    simpa [icoCycleIndex] using ico_three_sharp_cycle 5 1 3 h513
  have h250 : icoThreeSharpCertificate 2 5 0 := by
    simpa [icoFlipZIndex] using ico_three_sharp_flip 2 4 1 h241
  have h412 : icoThreeSharpCertificate 4 1 2 := by
    simpa [icoCycleIndex] using ico_three_sharp_cycle 2 5 0 h250
  have h034 : icoThreeSharpCertificate 0 3 4 := by
    simpa [icoCycleIndex] using ico_three_sharp_cycle 4 1 2 h412
  exact ⟨h025, h124, h034, h135⟩

end Continuance.OrbitalQuadrupole
